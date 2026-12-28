import SixBirdsBH.Replica.Gravitational.ReplicaPhysicalFeatureTransfer
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Empty Annular Variance and Real-Variable Marked Kernel Identification

Establishes the analytic Fourier and covariance transfer theorems for `PhysicalSourceSequence`:
1. `gaussian_cos_integral_univ`, `gaussian_cos_integral_Ioi`, `halfline_sin_ibp`,
   `sineTransform_canonHeatDeriv`, and `physicalVRow_sq_sum_tendsto_annularCZZPair`:
   exact Gaussian cosine transform, half-line IBP, `L²` deformed heat derivative convergence, and
   moving-head convergence to the common empty annular variance `annularCZZPair S.C S.b₀ β β S.Z_Dir`.
2. `inv_sinh_half_hasSum`, `cosh_add_cosh_cos_integral`, and `markedCosTransform_eq_primMarkedKernel`:
   real-variable identification of `(1/π) ∫₀^∞ cos(b s) (e^{-S E_s} Q_T(s) + e^{-T E_s} Q_S(s)) ds`
   with `primMarkedKernel C b S T` via `AddCircle` Fourier series and Gaussian convolution.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set PhysicalSourceSequence
open scoped BigOperators

/-! ### Section 1: Gaussian Cosine Transform, IBP, and Empty Annular Variance (`hCZZ_lim`) -/

section EmptyVariance

/-- Full-line Gaussian cosine integral `∫ cos(ω x) exp(-a x²) dx = √(π / a) exp(-ω² / (4 a))`. -/
theorem gaussian_cos_integral_univ {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, Real.cos (ω * x) * Real.exp (-a * x ^ 2) =
      Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) := by
  have hfg := _root_.fourierIntegral_gaussian (b := (a : ℂ)) (by simpa using ha) (ω : ℂ)
  have hint : Integrable (fun x : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) volume :=
    (_root_.integrable_cexp_quadratic (b := (a : ℂ)) (by simpa using ha) (Complex.I * (ω : ℂ)) 0).congr
      (Eventually.of_forall fun x => by dsimp only; rw [← Complex.exp_add]; congr 1; ring)
  have hre_lhs : (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ x : ℝ, Real.cos (ω * x) * Real.exp (-a * x ^ 2) := by
    change RCLike.re (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) = _
    rw [← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [RCLike.re_to_complex,
      show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(a : ℂ) * (x : ℂ) ^ 2 = ((-a * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re, Complex.mul_re,
      ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hre_rhs : (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(ω : ℂ) ^ 2 / (4 * (a : ℂ)))).re =
      Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) := by
    rw [show ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), Complex.ofReal_div]; norm_num,
      show -(ω : ℂ) ^ 2 / (4 * (a : ℂ)) = ((-ω ^ 2 / (4 * a) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre_lhs, hfg, hre_rhs]

/-- Exact Gaussian cosine integral `∫₀^∞ cos(b s) exp(-β s² / (2 C)) ds = π T_C(β, b)`. -/
theorem gaussian_cos_integral_Ioi {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) (b : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * Real.exp (-β * diracEnergyS C s) =
      Real.pi * ReplicaDirac.jtTrumpet C β b := by
  set a : ℝ := β / (2 * C)
  have ha : 0 < a := by positivity
  have hint_r : Integrable (fun x : ℝ => Real.cos (b * x) * Real.exp (-a * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq ha).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))
  have hhalf : ∫ x in Ioi (0 : ℝ), Real.cos (b * x) * Real.exp (-a * x ^ 2) =
      (1 / 2) * ∫ x : ℝ, Real.cos (b * x) * Real.exp (-a * x ^ 2) := by
    have hneg : ∫ x in (Ioi (0 : ℝ))ᶜ, Real.cos (b * x) * Real.exp (-a * x ^ 2) =
        ∫ x in Ioi (0 : ℝ), Real.cos (b * x) * Real.exp (-a * x ^ 2) := by
      rw [compl_Ioi, MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_neg_eq_self _ (volume : Measure ℝ)]
      congr 1; ext s; by_cases hs : 0 < s
      · simp [Set.indicator, hs, show -s < 0 by linarith, Real.cos_neg]
      · simp [Set.indicator, hs, show ¬ -s < 0 by linarith]
    linarith [integral_add_compl (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi hint_r, hneg]
  have hrew_E : (fun s => Real.cos (b * s) * Real.exp (-β * diracEnergyS C s)) = fun s => Real.cos (b * s) * Real.exp (-a * s ^ 2) := by
    ext s; unfold diracEnergyS; dsimp only [a]; congr 2; ring
  rw [hrew_E, hhalf, gaussian_cos_integral_univ ha b]; unfold ReplicaDirac.jtTrumpet
  rw [show -b ^ 2 / (4 * a) = -C * b ^ 2 / (2 * β) by dsimp only [a]; field_simp [hC.ne', hβ.ne']; ring]
  have hpref : (1 / 2) * Real.sqrt (Real.pi / a) = Real.pi * Real.sqrt (C / (2 * Real.pi * β)) := by
    rw [← Real.sqrt_sq (show 0 ≤ (1 / 2) * Real.sqrt (Real.pi / a) by positivity),
      ← Real.sqrt_sq (show 0 ≤ Real.pi * Real.sqrt (C / (2 * Real.pi * β)) by positivity),
      mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    congr 1; dsimp only [a]; field_simp [hC.ne', hβ.ne', Real.pi_pos.ne']
  rw [← mul_assoc, hpref, mul_assoc]

/-- General half-line sine/cosine IBP: `∫₀^∞ sin(b s) f'(s) ds = -b ∫₀^∞ cos(b s) f(s) ds`. -/
theorem halfline_sin_ibp {f f' : ℝ → ℝ} {b : ℝ}
    (hf_d : ∀ s ≥ 0, HasDerivAt f (f' s) s)
    (hf_L1 : IntegrableOn f (Ioi 0) volume) (hf'_L1 : IntegrableOn f' (Ioi 0) volume)
    (hf_zero : Tendsto f atTop (𝓝 0)) :
    ∫ s in Ioi (0 : ℝ), Real.sin (b * s) * f' s = -b * ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * f s := by
  have hi1 : IntegrableOn (fun s => Real.sin (b * s) * f' s) (Ioi 0) volume :=
    hf'_L1.abs.mono' ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hf'_L1.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))
  have hi2 : IntegrableOn (fun s => b * Real.cos (b * s) * f s) (Ioi 0) volume :=
    (hf_L1.abs.const_mul |b|).mono' (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable).mul hf_L1.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg _)))
  have hftc : ∀ R ≥ 0, (∫ s in (0 : ℝ)..R, (Real.sin (b * s) * f' s + b * Real.cos (b * s) * f s)) = Real.sin (b * R) * f R := fun R hR => by
    have hd : ∀ s ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t => Real.sin (b * t) * f t) (Real.sin (b * s) * f' s + b * Real.cos (b * s) * f s) s := fun s hs => by
      rw [Set.uIcc_of_le hR] at hs
      have hsin : HasDerivAt (fun t => Real.sin (b * t)) (b * Real.cos (b * s)) s := by
        convert (Real.hasDerivAt_sin (b * s)).comp s (by simpa using (hasDerivAt_id s).const_mul b) using 1; ring
      convert hsin.mul (hf_d s hs.1) using 1; ring
    simpa [Real.sin_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (IntegrableOn.mono_set (hi1.add hi2) Ioc_subset_Ioi_self))
  have hlim_rhs : Tendsto (fun R : ℝ => Real.sin (b * R) * f R) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun R => ‖f R‖)
      (Eventually.of_forall fun R => by dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
      (by simpa using hf_zero.norm)
  have hsum0 : ∫ s in Ioi (0 : ℝ), (Real.sin (b * s) * f' s + b * Real.cos (b * s) * f s) = 0 :=
    tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (hi1.add hi2) tendsto_id).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => hftc R hR)) hlim_rhs
  rw [integral_add hi1 hi2] at hsum0
  have hpull : ∫ s in Ioi (0 : ℝ), b * Real.cos (b * s) * f s = b * ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * f s := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
  linarith

/-- Canonical heat derivative `z'_β(s) = -(β s / C) exp(-β s² / (2 C))`. -/
def canonHeatDeriv (C β s : ℝ) : ℝ := -(β * s / C) * Real.exp (-β * diracEnergyS C s)

lemma integrableOn_canonHeatDeriv {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    IntegrableOn (canonHeatDeriv C β) (Ioi 0) volume := by
  have ha : 0 < β / (2 * C) := by positivity
  refine ((integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 1)).const_mul (β / C)).integrableOn.mono'
    (by unfold canonHeatDeriv diracEnergyS; fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  unfold canonHeatDeriv diracEnergyS
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _), Real.rpow_one,
    show -β * (s ^ 2 / (2 * C)) = -(β / (2 * C)) * s ^ 2 by ring]; ring_nf; exact le_rfl

lemma sineTransform_canonHeatDeriv {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) (b : ℝ) :
    sineTransform (canonHeatDeriv C β) b = -Real.sqrt (2 * Real.pi) * b * ReplicaDirac.jtTrumpet C β b := by
  have ha : 0 < β / (2 * C) := by positivity
  have hf_d : ∀ s ≥ 0, HasDerivAt (fun t => Real.exp (-β * diracEnergyS C t)) (canonHeatDeriv C β s) s := fun s _ => by
    unfold diracEnergyS canonHeatDeriv
    have h1 : HasDerivAt (fun t : ℝ => -β * (t ^ 2 / (2 * C))) (-(β * s / C)) s := by
      convert (((hasDerivAt_pow 2 s).div_const (2 * C)).const_mul (-β)) using 1; field_simp [hC.ne']; ring
    convert h1.exp using 1; unfold diracEnergyS; ring
  have hf_L1 : IntegrableOn (fun s => Real.exp (-β * diracEnergyS C s)) (Ioi 0) volume := by
    rw [show (fun s => Real.exp (-β * diracEnergyS C s)) = fun s => Real.exp (-(β / (2 * C)) * s ^ 2) by ext s; unfold diracEnergyS; congr 1; ring]
    exact (integrable_exp_neg_mul_sq ha).integrableOn
  have hf_zero : Tendsto (fun s => Real.exp (-β * diracEnergyS C s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop ha)).congr fun s => by
      dsimp only [Function.comp_apply]; unfold diracEnergyS; ring)
  unfold sineTransform
  rw [halfline_sin_ibp hf_d hf_L1 (integrableOn_canonHeatDeriv hC hβ) hf_zero, gaussian_cos_integral_Ioi hC hβ b]
  have hsq : Real.sqrt (2 / Real.pi) * Real.pi = Real.sqrt (2 * Real.pi) := by
    calc Real.sqrt (2 / Real.pi) * Real.pi = Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi ^ 2) := by rw [Real.sqrt_sq Real.pi_pos.le]
      _ = Real.sqrt (2 / Real.pi * Real.pi ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (2 * Real.pi) := by congr 1; field_simp [Real.pi_pos.ne']
  calc Real.sqrt (2 / Real.pi) * (-b * (Real.pi * ReplicaDirac.jtTrumpet C β b))
      = -(Real.sqrt (2 / Real.pi) * Real.pi) * b * ReplicaDirac.jtTrumpet C β b := by ring
    _ = _ := by rw [hsq]

/-- Zero-extended cutoff deformed heat derivative `χ_k(x_k(s)) ∂_s[exp(-β E_k(s))]`. -/
def deformedHeatDeriv (S : PhysicalSourceSequence) (k : ℕ) (β s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) (Real.pi / mesh k) then
    S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s)) *
      deriv (fun u => Real.exp (-β * S.E_q k u)) (S.a_raw k * Real.cos (mesh k * s)) *
      (-(S.a_raw k * mesh k * Real.sin (mesh k * s)))
  else 0

lemma deformedHeatDeriv_eq_chain (S : PhysicalSourceSequence) (k : ℕ) (β : ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)) :
    deformedHeatDeriv S k β s =
      S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s)) *
        Real.exp (-β * S.E_pull k s) * (-β * deriv (S.E_pull k) s) := by
  have hm := mesh_pos k
  have hsin_pos : 0 < Real.sin (mesh k * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hs.1)
    (by have := mul_lt_mul_of_pos_left hs.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this)
  have hcos_lt : |Real.cos (mesh k * s)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (mesh k * s), sq_pos_of_pos hsin_pos]
  set x : ℝ := S.a_raw k * Real.cos (mesh k * s)
  have hx_open : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k) := by rw [abs_lt] at hcos_lt; exact ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩
  have hxE := ((S.hEq_C1 k).differentiableOn (by norm_num) x hx_open).differentiableAt (isOpen_Ioo.mem_nhds hx_open) |>.hasDerivAt
  have hcos_d : HasDerivAt (fun t => S.a_raw k * Real.cos (mesh k * t)) (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) s := by
    convert ((Real.hasDerivAt_cos (mesh k * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (mesh k))).const_mul (S.a_raw k) using 1; ring
  have hE_der : deriv (S.E_pull k) s = deriv (S.E_q k) x * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) := (hxE.comp s hcos_d).deriv
  unfold deformedHeatDeriv; rw [if_pos hs, ((hxE.const_mul (-β)).exp).deriv]
  change S.commonCutoff k x * (Real.exp (-β * S.E_pull k s) * (-β * deriv (S.E_q k) x)) * (-(S.a_raw k * mesh k * Real.sin (mesh k * s))) = _
  rw [hE_der]; ring

lemma deformedHeatDeriv_continuousOn (S : PhysicalSourceSequence) (k : ℕ) (β : ℝ) :
    ContinuousOn (deformedHeatDeriv S k β) (Icc 0 (Real.pi / mesh k)) := by
  have hspec := S.commonCutoff_spec k
  set a_lo := -(S.a_raw k) + S.commonWidth k; set a_hi := S.a_raw k - S.commonWidth k
  have hsub : Icc a_lo a_hi ⊆ Ioo (-(S.a_raw k)) (S.a_raw k) := fun x hx => ⟨by linarith [hx.1, hspec.1], by linarith [hx.2, hspec.1]⟩
  have hder_c : ContinuousOn (deriv (fun u => Real.exp (-β * S.E_q k u))) (Icc a_lo a_hi) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ((S.hEq_cont k).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩))).mul
      (continuousOn_const.mul (((S.hEq_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub))).congr fun x hx =>
        ((((S.hEq_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt).const_mul (-β)).exp.deriv
  set H_x : ℝ → ℝ := fun x => S.commonCutoff k x * (if x ∈ Icc a_lo a_hi then deriv (fun u => Real.exp (-β * S.E_q k u)) x else 0)
  have hH_c : ContinuousOn H_x (Icc (-(S.a_raw k)) (S.a_raw k)) := by
    have h1 : ContinuousOn H_x (Icc a_lo a_hi) := (hspec.2.2.1.continuous.continuousOn.mul hder_c).congr fun x hx => by dsimp only [H_x]; rw [if_pos hx]; rfl
    have h2 : ContinuousOn H_x (Icc (-(S.a_raw k)) a_lo) := continuousOn_const.congr fun x hx => by dsimp only [H_x]; rw [hspec.2.2.2.2.1 x (Or.inl hx.2), zero_mul]
    have h3 : ContinuousOn H_x (Icc a_hi (S.a_raw k)) := continuousOn_const.congr fun x hx => by dsimp only [H_x]; rw [hspec.2.2.2.2.1 x (Or.inr hx.1), zero_mul]
    have h12 : ContinuousOn H_x (Icc (-(S.a_raw k)) a_hi) := by
      rw [(Set.Icc_union_Icc_eq_Icc (by linarith [hspec.1] : -(S.a_raw k) ≤ a_lo) (by linarith [hspec.1, hspec.2.1] : a_lo ≤ a_hi)).symm]
      exact h2.union_of_isClosed h1 isClosed_Icc isClosed_Icc
    rw [(Set.Icc_union_Icc_eq_Icc (by linarith [hspec.1, hspec.2.1] : -(S.a_raw k) ≤ a_hi) (by linarith [hspec.1] : a_hi ≤ S.a_raw k)).symm]
    exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc
  refine ((hH_c.comp (by fun_prop : Continuous fun s => S.a_raw k * Real.cos (mesh k * s)).continuousOn fun s _ => S.pull_cos_mem_Icc k s).mul
    (by fun_prop : Continuous fun s => -(S.a_raw k * mesh k * Real.sin (mesh k * s))).continuousOn).congr fun s hs => ?_
  unfold deformedHeatDeriv; dsimp only [Pi.mul_apply, Function.comp_apply, H_x]
  by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
  · rw [if_pos hio]
    by_cases hb : S.a_raw k * Real.cos (mesh k * s) ∈ Icc a_lo a_hi
    · rw [if_pos hb]
    · rw [if_neg hb]; rw [Set.mem_Icc, not_and_or] at hb
      rw [hspec.2.2.2.2.1 _ (hb.elim (fun h => Or.inl (le_of_not_ge h)) (fun h => Or.inr (le_of_not_ge h)))]; ring
  · rw [if_neg hio]; rw [Set.mem_Ioo, not_and_or] at hio
    have hsin0 : Real.sin (mesh k * s) = 0 := hio.elim
      (fun h => by rw [le_antisymm (le_of_not_gt h) hs.1, mul_zero, Real.sin_zero])
      (fun h => by rw [le_antisymm hs.2 (le_of_not_gt h), mul_div_cancel₀ _ (mesh_pos k).ne', Real.sin_pi])
    simp [hsin0]

lemma deformedHeatDeriv_L2_tendsto (S : PhysicalSourceSequence) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => ∫ s in (0 : ℝ)..(Real.pi / mesh k), (deformedHeatDeriv S k β s - canonHeatDeriv S.C β s) ^ 2) atTop (𝓝 0) := by
  have ha1 : 0 < 2 * β * S.c_star := by have := S.hc_star; positivity
  have ha2 : 0 < β / S.C := by have := S.hC; positivity
  have hdom : IntegrableOn (fun s : ℝ => 2 * (β / S.C) ^ 2 * (s ^ 2 * Real.exp (-(2 * β * S.c_star) * s ^ 2)) +
      2 * (β / S.C) ^ 2 * (s ^ 2 * Real.exp (-(β / S.C) * s ^ 2))) (Ioi 0) volume := by
    have hi1 : IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-(2 * β * S.c_star) * s ^ 2)) (Ioi 0) volume := by
      simpa [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] using (integrable_rpow_mul_exp_neg_mul_sq ha1 (by norm_num : (-1 : ℝ) < 2)).integrableOn
    have hi2 : IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-(β / S.C) * s ^ 2)) (Ioi 0) volume := by
      simpa [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] using (integrable_rpow_mul_exp_neg_mul_sq ha2 (by norm_num : (-1 : ℝ) < 2)).integrableOn
    exact (hi1.const_mul _).add (hi2.const_mul _)
  have hbd_pt : ∀ k : ℕ, ∀ s ∈ Ioi (0 : ℝ), ‖(deformedHeatDeriv S k β s - canonHeatDeriv S.C β s) ^ 2‖ ≤
      2 * (β / S.C) ^ 2 * (s ^ 2 * Real.exp (-(2 * β * S.c_star) * s ^ 2)) +
      2 * (β / S.C) ^ 2 * (s ^ 2 * Real.exp (-(β / S.C) * s ^ 2)) := fun k s (hs : 0 < s) => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : (deformedHeatDeriv S k β s) ^ 2 ≤ (β / S.C) ^ 2 * (s ^ 2 * Real.exp (-(2 * β * S.c_star) * s ^ 2)) := by
      by_cases hio : s ∈ Ioo (0 : ℝ) (Real.pi / mesh k)
      · have hχ := (S.commonCutoff_spec k).2.2.2.1 (S.a_raw k * Real.cos (mesh k * s))
        have hlb : S.c_star * s ^ 2 ≤ S.E_pull k s := S.hE_lb k s hio
        have habs : |deformedHeatDeriv S k β s| ≤ (β / S.C) * s * Real.exp (-β * S.c_star * s ^ 2) := by
          rw [deformedHeatDeriv_eq_chain S k β hio, abs_mul, abs_mul, abs_of_nonneg hχ.1, abs_of_pos (Real.exp_pos _), abs_mul, abs_neg, abs_of_pos hβ, mul_assoc]
          refine (mul_le_of_le_one_left (by positivity) hχ.2).trans ?_
          have hE := Real.exp_le_exp.mpr (by nlinarith : -β * S.E_pull k s ≤ -β * S.c_star * s ^ 2)
          exact (mul_le_mul hE (mul_le_mul_of_nonneg_left (S.hE_deriv_bd k s hio) hβ.le) (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by
          rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
            show -β * S.c_star * s ^ 2 + -β * S.c_star * s ^ 2 = -(2 * β * S.c_star) * s ^ 2 by ring]; ring)
      · unfold deformedHeatDeriv; rw [if_neg hio, zero_pow two_ne_zero]; positivity
    have h2 : (canonHeatDeriv S.C β s) ^ 2 = (β / S.C) ^ 2 * (s ^ 2 * Real.exp (-(β / S.C) * s ^ 2)) := by
      unfold canonHeatDeriv diracEnergyS; rw [mul_pow, neg_sq, sq (Real.exp _), ← Real.exp_add,
        show -β * (s ^ 2 / (2 * S.C)) + -β * (s ^ 2 / (2 * S.C)) = -(β / S.C) * s ^ 2 by field_simp [S.hC.ne']; ring]; ring
    nlinarith [sq_nonneg (deformedHeatDeriv S k β s + canonHeatDeriv S.C β s)]
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (fun s => (deformedHeatDeriv S k β s - canonHeatDeriv S.C β s) ^ 2) (volume.restrict (Ioi 0)) := fun k => by
    have heq : deformedHeatDeriv S k β = Set.indicator (Ioo 0 (Real.pi / mesh k)) (deformedHeatDeriv S k β) := by
      ext s; by_cases h : s ∈ Ioo 0 (Real.pi / mesh k)
      · exact (Set.indicator_of_mem h _).symm
      · rw [Set.indicator_of_notMem h]; unfold deformedHeatDeriv; rw [if_neg h]
    have hm : AEStronglyMeasurable (deformedHeatDeriv S k β) (volume.restrict (Ioi 0)) := by
      rw [heq]
      exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (((deformedHeatDeriv_continuousOn S k β).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self
    exact (hm.sub (by unfold canonHeatDeriv diracEnergyS; fun_prop : Continuous _).aestronglyMeasurable).pow 2
  have hIoi : Tendsto (fun k => ∫ s in Ioi (0 : ℝ), (deformedHeatDeriv S k β s - canonHeatDeriv S.C β s) ^ 2) atTop (𝓝 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _ hmeas_k hdom
      (fun k => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hbd_pt k)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          have hev : ∀ᶠ k : ℕ in atTop, s ∈ Ioo (0 : ℝ) (Real.pi / mesh k) :=
            (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos).eventually
              (Filter.eventually_gt_atTop s)).mono fun k hk => ⟨hs, by rw [pi_div_mesh]; exact hk⟩
          have hχ : Tendsto (fun k => S.commonCutoff k (S.a_raw k * Real.cos (mesh k * s))) atTop (𝓝 1) :=
            tendsto_const_nhds.congr' ((S.commonCutoff_eventually_one hs).mono fun _ h => h.symm)
          have hpt : Tendsto (fun k => deformedHeatDeriv S k β s) atTop (𝓝 (canonHeatDeriv S.C β s)) :=
            (((hχ.mul ((Real.continuous_exp.tendsto _).comp ((S.hE_lim s hs).const_mul (-β)))).mul ((S.hE'_lim s hs).const_mul (-β))).congr'
              (hev.mono fun k hk => (deformedHeatDeriv_eq_chain S k β hk).symm)).trans (le_of_eq (by congr 1; unfold canonHeatDeriv; ring))
          simpa using (hpt.sub (tendsto_const_nhds (x := canonHeatDeriv S.C β s))).pow 2)
  refine squeeze_zero (fun k => intervalIntegral.integral_nonneg (div_nonneg Real.pi_pos.le (mesh_pos k).le) fun _ _ => sq_nonneg _) ?_ hIoi
  intro k; rw [intervalIntegral.integral_of_le (div_nonneg Real.pi_pos.le (mesh_pos k).le)]
  exact setIntegral_mono_set (hdom.mono' (hmeas_k k) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hbd_pt k))))
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)

lemma physicalVRow_eq_finiteSineCoeff (S : PhysicalSourceSequence) (k : ℕ) {β : ℝ} (n : (S.toPhysicalData k).I) :
    (S.toPhysicalData k).physicalVRow β n =
      ((-(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) *
        finiteSineCoeff (mesh k) n.1 (deformedHeatDeriv S k β) : ℝ) : ℂ) := by
  let P := S.toPhysicalData k
  have hm := mesh_pos k; have hpiℓ : 0 ≤ Real.pi / mesh k := div_nonneg Real.pi_pos.le hm.le
  have hsub : Icc P.a_lo P.a_hi ⊆ Ioo (-P.a_raw) P.a_raw := fun x hx => ⟨lt_of_lt_of_le P.ha_lo hx.1, lt_of_le_of_lt hx.2 P.ha_hi⟩
  have hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / mesh k), P.h_q (P.a_raw * Real.cos (mesh k * s)) ≠ 0 := fun s hs => by
    have hsin_pos : 0 < Real.sin (mesh k * s) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hs.1)
      (by have := mul_lt_mul_of_pos_left hs.2 hm; rwa [mul_div_cancel₀ _ hm.ne'] at this)
    have hcos_lt : |Real.cos (mesh k * s)| < 1 := by rw [abs_lt]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (mesh k * s), sq_pos_of_pos hsin_pos]
    rw [abs_lt] at hcos_lt; dsimp only [P, PhysicalSourceSequence.toPhysicalData]
    exact (S.hhq_pos_open k _ ⟨by nlinarith [S.ha_raw k], by nlinarith [S.ha_raw k]⟩).ne'
  have hfd : ∀ x ∈ Icc P.a_lo P.a_hi, HasDerivAt (fun u => Real.exp (-β * P.E_q u)) (deriv (fun u => Real.exp (-β * P.E_q u)) x) x := fun x hx =>
    (((((S.hEq_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt).const_mul (-β)).exp).differentiableAt.hasDerivAt
  have hfdc : ContinuousOn (deriv (fun u => Real.exp (-β * P.E_q u))) (Icc P.a_lo P.a_hi) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ((S.hEq_cont k).mono fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩))).mul
      (continuousOn_const.mul (((S.hEq_C1 k).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub))).congr fun x hx =>
        ((((S.hEq_C1 k).differentiableOn (by norm_num) x (hsub hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx)) |>.hasDerivAt).const_mul (-β)).exp.deriv
  have hrow := P.physical_signed_row_interior hm (S.modeWeight_bounds k n.1).1 (S.hr_fac k) hhq_ne hfd hfdc (n := n)
  unfold PhysicalCoMovingDensityData.physicalVRow FiniteHeadDensitySource.scaledLinearRow
  congr 1; dsimp only [PhysicalCoMovingDensityData.toFiniteHeadDensitySource]
  rw [hrow]
  have hint : ∫ s in (0 : ℝ)..(Real.pi / mesh k), P.χ (P.a_raw * Real.cos (mesh k * s)) * Real.sin (mesh k * (n.1 : ℝ) * s) *
        ((if P.a_raw * Real.cos (mesh k * s) ∈ Icc P.a_lo P.a_hi then deriv (fun u => Real.exp (-β * P.E_q u)) (P.a_raw * Real.cos (mesh k * s)) else 0) *
          (-(P.a_raw * mesh k * Real.sin (mesh k * s)))) =
      ∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedHeatDeriv S k β s := by
    rw [intervalIntegral.integral_of_le hpiℓ, intervalIntegral.integral_of_le hpiℓ, MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    unfold deformedHeatDeriv; rw [if_pos hs]
    by_cases hb : P.a_raw * Real.cos (mesh k * s) ∈ Icc P.a_lo P.a_hi
    · rw [if_pos hb]; dsimp only [P, PhysicalSourceSequence.toPhysicalData]; ring
    · rw [if_neg hb]; have hχ0 := P.hχ_supp _ (fun h => hb ⟨h.1.le, h.2.le⟩)
      dsimp only [P, PhysicalSourceSequence.toPhysicalData] at hχ0 ⊢; rw [hχ0]; ring
  rw [hint]; unfold finiteSineCoeff; dsimp only [P, PhysicalSourceSequence.toPhysicalData]
  have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast (S.headIdx_mem_bounds k n.2).1
  have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * Real.sqrt (2 * mesh k / Real.pi) =
      Real.sqrt (mesh k * S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by have := (S.modeWeight_bounds k n.1).1; positivity)]
    congr 1; field_simp [Real.pi_pos.ne', hm.ne', hn_pos.ne']
  rw [show -(1 / Real.pi) * Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) *
      (Real.sqrt (2 * mesh k / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedHeatDeriv S k β s) =
      -(1 / Real.pi) * (Real.sqrt (Real.pi / 2) * Real.sqrt (S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) * Real.sqrt (2 * mesh k / Real.pi)) *
      ∫ s in (0 : ℝ)..(Real.pi / mesh k), Real.sin (mesh k * (n.1 : ℝ) * s) * deformedHeatDeriv S k β s by ring, hsq]

/-- **Common Empty Annular Variance Limit (`hCZZ_lim`):**
`∑ n : (S.toPhysicalData k).I, ((S.toPhysicalData k).physicalVRow β n)^2 → annularCZZPair S.C S.b₀ β β S.Z_Dir`. -/
theorem physicalVRow_sq_sum_tendsto_annularCZZPair (S : PhysicalSourceSequence) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => ∑ n : (S.toPhysicalData k).I, ((S.toPhysicalData k).physicalVRow β n) ^ 2)
      atTop (𝓝 (annularCZZPair S.C S.b₀ β β S.Z_Dir : ℂ)) := by
  have hsum_eq : ∀ k : ℕ, ∑ n : (S.toPhysicalData k).I, ((S.toPhysicalData k).physicalVRow β n) ^ 2 =
      (((1 / Real.pi ^ 2) * weightedSineBilinear (mesh k) (S.headIdx k) (S.modeWeight k)
        (deformedHeatDeriv S k β) (deformedHeatDeriv S k β) : ℝ) : ℂ) := fun k => by
    have hpt : ∀ n : (S.toPhysicalData k).I, ((S.toPhysicalData k).physicalVRow β n) ^ 2 =
        (((1 / Real.pi ^ 2) * ((Real.pi / 2) * ((S.modeWeight k n.1 / (mesh k * (n.1 : ℝ))) *
          finiteSineCoeff (mesh k) n.1 (deformedHeatDeriv S k β) * finiteSineCoeff (mesh k) n.1 (deformedHeatDeriv S k β))) : ℝ) : ℂ) := fun n => by
      rw [physicalVRow_eq_finiteSineCoeff S k n, ← Complex.ofReal_pow]; congr 1
      have hW := (S.modeWeight_bounds k n.1).1
      have hbn : 0 < mesh k * (n.1 : ℝ) := S.hb₀.trans_le (S.headIdx_mem_bounds k n.2).2.1
      rw [mul_pow, mul_pow, mul_pow, neg_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (div_nonneg hW hbn.le)]; ring
    rw [Finset.sum_congr rfl fun n _ => hpt n, ← Complex.ofReal_sum]; congr 1
    unfold weightedSineBilinear; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_coe_sort (S.headIdx k) (fun n => 1 / Real.pi ^ 2 * (Real.pi / 2 *
      (S.modeWeight k n / (mesh k * (n : ℝ)) * finiteSineCoeff (mesh k) n (deformedHeatDeriv S k β) *
        finiteSineCoeff (mesh k) n (deformedHeatDeriv S k β))))
  simp_rw [hsum_eq]; refine (Complex.continuous_ofReal.tendsto _).comp ?_
  have hL2 : IntegrableOn (fun s => (canonHeatDeriv S.C β s) ^ 2) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun s : ℝ => (β / S.C) ^ 2 * (s ^ 2 * Real.exp (-(β / S.C) * s ^ 2))) (Ioi 0) volume := by
      simpa [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] using
        ((integrable_rpow_mul_exp_neg_mul_sq (show 0 < β / S.C by have := S.hC; positivity) (by norm_num : (-1 : ℝ) < 2)).const_mul ((β / S.C) ^ 2)).integrableOn
    exact h1.congr_fun (fun s _ => by
      unfold canonHeatDeriv diracEnergyS; rw [mul_pow, neg_sq, sq (Real.exp _), ← Real.exp_add,
        show -β * (s ^ 2 / (2 * S.C)) + -β * (s ^ 2 / (2 * S.C)) = -(β / S.C) * s ^ 2 by field_simp [S.hC.ne']; ring]; ring) measurableSet_Ioi
  have hlim := (weightedSineBilinear_headIdx_tendsto S (fun k => deformedHeatDeriv_continuousOn S k β)
    (fun k => deformedHeatDeriv_continuousOn S k β) (by unfold canonHeatDeriv diracEnergyS; fun_prop)
    (by unfold canonHeatDeriv diracEnergyS; fun_prop) (integrableOn_canonHeatDeriv S.hC hβ)
    (integrableOn_canonHeatDeriv S.hC hβ) hL2 hL2 (deformedHeatDeriv_L2_tendsto S hβ)
    (deformedHeatDeriv_L2_tendsto S hβ)).const_mul (1 / Real.pi ^ 2)
  refine hlim.trans (le_of_eq ?_); congr 1
  rw [← mul_assoc, ← integral_const_mul]; unfold annularCZZPair
  refine setIntegral_congr_fun measurableSet_Ioi fun b (hb : S.b₀ < b) => ?_
  rw [sineTransform_canonHeatDeriv S.hC hβ b]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hb_ne : b ≠ 0 := (S.hb₀.trans hb).ne'
  calc 1 / Real.pi ^ 2 * (Real.pi / 2) * (S.Z_Dir b / b * (-Real.sqrt (2 * Real.pi) * b * ReplicaDirac.jtTrumpet S.C β b) *
          (-Real.sqrt (2 * Real.pi) * b * ReplicaDirac.jtTrumpet S.C β b))
      = (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) ^ 2) * (b * S.Z_Dir b * ReplicaDirac.jtTrumpet S.C β b * ReplicaDirac.jtTrumpet S.C β b) := by
        field_simp [Real.pi_pos.ne', hb_ne]
    _ = _ := by rw [hsq]; field_simp [Real.pi_pos.ne']

end EmptyVariance

/-! ### Section 2: Real-Variable Identification `M_co,C(b; S, T) = primMarkedKernel C b S T` -/

section MarkedKernelIdentification

lemma continuous_diracBareKernelS {C : ℝ} (hC : 0 < C) :
    Continuous (fun q : ℝ × ℝ => diracBareKernelS C q.1 q.2) := by
  unfold diracBareKernelS
  exact continuous_const.div (continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_fst)).add
    (Real.continuous_cosh.comp (continuous_const.mul continuous_snd)))) fun q =>
      (mul_pos (by positivity : 0 < 2 * C) (add_pos (Real.cosh_pos _) (Real.cosh_pos _))).ne'

lemma continuous_diracRhoS : Continuous diracRhoS := by
  unfold diracRhoS; exact (continuous_id.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).div_const _

lemma abs_sinh_eq (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h), Real.sinh_neg]

lemma integrable_exp_neg_two_pi_abs : Integrable (fun u : ℝ => Real.exp (-2 * Real.pi * |u|)) volume := by
  have hp : Integrable (Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ => Real.exp (-(2 * Real.pi) * u))) volume :=
    (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(2 * Real.pi) < 0) 0).integrable_indicator measurableSet_Ioi
  refine (hp.add hp.comp_neg).congr ?_
  have hae0 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hae0] with u hu
  dsimp only [Pi.add_apply, Function.comp_apply]
  rcases lt_or_gt_of_ne hu with h | h
  · simp [Set.indicator, not_lt.mpr h.le, show 0 < -u by linarith, abs_of_neg h]
  · simp [Set.indicator, h, show ¬ 0 < -u by linarith, abs_of_pos h]

lemma integrable_diracBareKernelS_left {C : ℝ} (hC : 0 < C) (r : ℝ) :
    Integrable (fun s : ℝ => diracBareKernelS C s r) volume := by
  refine (integrable_exp_neg_two_pi_abs.const_mul (Real.pi / C)).mono'
    ((continuous_diracBareKernelS hC).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (diracBareKernelS_pos hC s r).le]; unfold diracBareKernelS
  have hch : Real.exp (2 * Real.pi * |s|) / 2 ≤ Real.cosh (2 * Real.pi * s) := by
    rw [← Real.cosh_abs, Real.cosh_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; linarith [Real.exp_pos (-(2 * Real.pi * |s|))]
  have hlb : 2 * C * (Real.exp (2 * Real.pi * |s|) / 2) ≤ 2 * C * (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r)) := by
    nlinarith [Real.cosh_pos (2 * Real.pi * r)]
  exact (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hlb).trans_eq (by
    rw [show 2 * C * (Real.exp (2 * Real.pi * |s|) / 2) = C * Real.exp (2 * Real.pi * |s|) by ring,
      show -2 * Real.pi * |s| = -(2 * Real.pi * |s|) by ring, Real.exp_neg]; field_simp [hC.ne', (Real.exp_pos _).ne'])

/-- Exact real-variable partial-fraction expansion `1 / sinh(k / 2) = 2 / k + 4 k ∑_{m=1}^∞ (-1)^m / (k² + 4π² m²)`
proved via `has_pointwise_sum_fourier_series_of_summable` on `AddCircle (2π)` for `t ↦ cosh((k/(2π)) t)`. -/
lemma inv_sinh_half_hasSum {k : ℝ} (hk : 0 < k) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ (m + 1) / (k ^ 2 + 4 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2))
      ((1 / Real.sinh (k / 2) - 2 / k) / (4 * k)) := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set α : ℝ := k / (2 * Real.pi)
  have hα : 0 < α := by positivity
  let f₀ : ℝ → ℂ := fun t => ((Real.cosh (α * t) : ℝ) : ℂ)
  have hf₀_per : f₀ (-Real.pi) = f₀ (-Real.pi + 2 * Real.pi) := by
    dsimp only [f₀]; rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, mul_neg, Real.cosh_neg]
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) (-Real.pi) f₀,
      AddCircle.liftIco_continuous hf₀_per (by dsimp only [f₀]; fun_prop : Continuous _).continuousOn⟩
  have hF_eval : ∀ t ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi), F (t : AddCircle (2 * Real.pi)) = f₀ t := fun t ht =>
    AddCircle.liftIco_coe_apply (f := f₀) ht
  have hF0 : F 0 = 1 := by
    simpa [f₀] using hF_eval 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff F n =
      ((2 * k * Real.sinh (k / 2) * (-1 : ℝ) ^ n / (k ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2) : ℝ) : ℂ) := fun n => by
    rw [fourierCoeff_eq_intervalIntegral F n (-Real.pi)]
    have hcongr : ∫ x in (-Real.pi)..(-Real.pi + 2 * Real.pi), @fourier (2 * Real.pi) (-n) x • F x =
        ∫ x in (-Real.pi)..Real.pi, (Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) * ((Real.cosh (α * x) : ℝ) : ℂ)) := by
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [hF_eval x ⟨hx.1.le, by linarith [hx.2]⟩, smul_eq_mul, fourier_coe_apply]; dsimp only [f₀]; congr 2
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
      field_simp [h2pi]; push_cast; ring
    rw [hcongr, Complex.real_smul]
    have hreal_int : ∫ x in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) * ((Real.cosh (α * x) : ℝ) : ℂ) =
        ((∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) * Real.cosh (α * x) : ℝ) : ℂ) := by
      have hsplit : ∀ x : ℝ, Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) * ((Real.cosh (α * x) : ℝ) : ℂ) =
          ((Real.cos ((n : ℝ) * x) * Real.cosh (α * x) : ℝ) : ℂ) + Complex.I * ((-Real.sin ((n : ℝ) * x) * Real.cosh (α * x) : ℝ) : ℂ) := fun x => by
        rw [show Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) = ((-(n : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul, Real.cos_neg, Real.sin_neg]; push_cast; ring
      simp_rw [hsplit]
      rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x : ℝ => ((Real.cos ((n : ℝ) * x) * Real.cosh (α * x) : ℝ) : ℂ)).intervalIntegrable (-Real.pi) Real.pi)
          ((by fun_prop : Continuous fun x : ℝ => Complex.I * ((-Real.sin ((n : ℝ) * x) * Real.cosh (α * x) : ℝ) : ℂ)).intervalIntegrable (-Real.pi) Real.pi),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      have hodd : ∫ x in (-Real.pi)..Real.pi, -Real.sin ((n : ℝ) * x) * Real.cosh (α * x) = 0 := by
        have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) (fun x => -Real.sin ((n : ℝ) * x) * Real.cosh (α * x))
        simp only [neg_neg, mul_neg, Real.sin_neg, Real.cosh_neg] at hcomp
        have hneg : ∫ x in (-Real.pi)..Real.pi, -Real.sin ((n : ℝ) * x) * Real.cosh (α * x) =
            -(∫ x in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * x) * Real.cosh (α * x)) := by
          rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x _ => by ring
        linarith
      rw [hodd, Complex.ofReal_zero, mul_zero, add_zero]
    rw [hreal_int]
    have hcos_val : ∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) * Real.cosh (α * x) =
        2 * α * Real.sinh (k / 2) * (-1 : ℝ) ^ n / (α ^ 2 + (n : ℝ) ^ 2) := by
      have hden : α ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
      have hd : ∀ x ∈ uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t => (α * Real.sinh (α * t) * Real.cos ((n : ℝ) * t) +
            (n : ℝ) * Real.cosh (α * t) * Real.sin ((n : ℝ) * t)) / (α ^ 2 + (n : ℝ) ^ 2))
            (Real.cos ((n : ℝ) * x) * Real.cosh (α * x)) x := fun x _ => by
        have h1 : HasDerivAt (fun t => α * Real.sinh (α * t)) (α ^ 2 * Real.cosh (α * x)) x := by
          convert ((Real.hasDerivAt_sinh (α * x)).comp x (by simpa using (hasDerivAt_id x).const_mul α)).const_mul α using 1; ring
        have h2 : HasDerivAt (fun t => Real.cos ((n : ℝ) * t)) (-(n : ℝ) * Real.sin ((n : ℝ) * x)) x := by
          convert (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x (by simpa using (hasDerivAt_id x).const_mul (n : ℝ)) using 1; ring
        have h3 : HasDerivAt (fun t => (n : ℝ) * Real.cosh (α * t)) ((n : ℝ) * α * Real.sinh (α * x)) x := by
          convert ((Real.hasDerivAt_cosh (α * x)).comp x (by simpa using (hasDerivAt_id x).const_mul α)).const_mul (n : ℝ) using 1; ring
        have h4 : HasDerivAt (fun t => Real.sin ((n : ℝ) * t)) ((n : ℝ) * Real.cos ((n : ℝ) * x)) x := by
          convert (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x (by simpa using (hasDerivAt_id x).const_mul (n : ℝ)) using 1; ring
        convert ((h1.mul h2).add (h3.mul h4)).div_const (α ^ 2 + (n : ℝ) ^ 2) using 1; field_simp [hden]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x : ℝ => Real.cos ((n : ℝ) * x) * Real.cosh (α * x)).intervalIntegrable (-Real.pi) Real.pi)]
      have hαpi : α * Real.pi = k / 2 := by dsimp only [α]; field_simp [Real.pi_pos.ne']
      rw [mul_neg, mul_neg, Real.sinh_neg, Real.cos_neg, Real.cosh_neg, Real.sin_neg, hαpi,
        Real.sin_int_mul_pi n, Real.cos_int_mul_pi n]; ring
    rw [hcos_val, ← Complex.ofReal_mul]; congr 1
    dsimp only [α]; field_simp [Real.pi_pos.ne', (show k ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 ≠ 0 by positivity)]; ring
  let g : ℤ → ℝ := fun n => 2 * k * Real.sinh (k / 2) * (-1 : ℝ) ^ n / (k ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 2)
  have hsumm : Summable (fourierCoeff F) := by
    have hnat : Summable (fun m : ℕ => (2 * k * Real.sinh (k / 2)) / (4 * Real.pi ^ 2) * (1 / ((m : ℝ) ^ 2))) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
    have hZ : Summable (fun n : ℤ => (2 * k * Real.sinh (k / 2)) / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)) :=
      Summable.of_nat_of_neg (hnat.congr fun m => by push_cast; ring) (hnat.congr fun m => by push_cast; ring)
    have hreal_s : Summable g := by
      refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => (2 * k * Real.sinh (k / 2)) / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)) hZ ?_
      have hfin0 : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 :=
        Filter.eventually_cofinite.mpr (by convert Set.finite_singleton (0 : ℤ); ext n; simp)
      filter_upwards [hfin0] with n hn
      have hsh_pos : 0 < Real.sinh (k / 2) := Real.sinh_pos_iff.mpr (half_pos hk)
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
      dsimp only [g]; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, mul_one, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact (Complex.summable_ofReal.mpr hreal_s).congr fun n => (hcoeff n).symm
  have hsum_F := has_pointwise_sum_fourier_series_of_summable hsumm (0 : AddCircle (2 * Real.pi))
  simp_rw [hF0, fourier_eval_zero, smul_eq_mul, mul_one, hcoeff] at hsum_F
  have hsum_Z : HasSum g 1 := Complex.hasSum_ofReal.mp hsum_F
  have hg_pos : ∀ m : ℕ, g ((m + 1 : ℕ) : ℤ) = 2 * k * Real.sinh (k / 2) * (-1 : ℝ) ^ (m + 1) / (k ^ 2 + 4 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := fun m => by
    dsimp only [g]; rw [zpow_natCast]; push_cast; rfl
  have heven : ∀ m : ℕ, g (-((m : ℤ) + 1)) = g ((m + 1 : ℕ) : ℤ) := fun m => by
    dsimp only [g]; rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    have hpm : ((-1 : ℝ) ^ (m + 1))⁻¹ = (-1 : ℝ) ^ (m + 1) := by rcases neg_one_pow_eq_or ℝ (m + 1) with h | h <;> rw [h] <;> norm_num
    rw [hpm]; push_cast; ring
  have hsum_nat : HasSum (fun m : ℕ => g ((m + 1 : ℕ) : ℤ)) ((1 - 2 * Real.sinh (k / 2) / k) / 2) := by
    have h0 : g (0 : ℤ) = 2 * Real.sinh (k / 2) / k := by dsimp only [g]; simp; field_simp [hk.ne']
    have hpos_s : Summable (fun m : ℕ => g ((m + 1 : ℕ) : ℤ)) :=
      hsum_Z.summable.comp_injective (fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) => by omega)
    set S_nat := ∑' m : ℕ, g ((m + 1 : ℕ) : ℤ)
    have hnat0 : HasSum (fun m : ℕ => g (m : ℤ)) (g 0 + S_nat) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, add_sub_cancel_left]; exact hpos_s.hasSum
    have hneg0 : HasSum (fun m : ℕ => g (-((m : ℤ) + 1))) S_nat := by
      rw [show (fun m : ℕ => g (-((m : ℤ) + 1))) = fun m => g ((m + 1 : ℕ) : ℤ) from funext heven]; exact hpos_s.hasSum
    have heq1 : g 0 + S_nat + S_nat = 1 := tendsto_nhds_unique (HasSum.of_nat_of_neg_add_one (f := g) hnat0 hneg0) hsum_Z
    rw [h0] at heq1; rw [show (1 - 2 * Real.sinh (k / 2) / k) / 2 = S_nat by linarith]; exact hpos_s.hasSum
  have hsh_pos : 0 < Real.sinh (k / 2) := Real.sinh_pos_iff.mpr (half_pos hk)
  refine ((hsum_nat.mul_left (1 / (2 * k * Real.sinh (k / 2)))).congr_fun fun m => ?_).trans (le_of_eq ?_)
  · rw [hg_pos m]; field_simp [hk.ne', hsh_pos.ne']
  · congr 1; field_simp [hk.ne', hsh_pos.ne']; ring

/-- Exact real-variable cosine transform of `1 / (cosh(2π s) + cosh(2π r))` for `r > 0`, `k ≠ 0`. -/
theorem cosh_add_cosh_cos_integral {r k : ℝ} (hr : 0 < r) (hk : k ≠ 0) :
    ∫ s : ℝ, Real.cos (k * s) / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r)) =
      Real.sin (k * r) / (Real.sinh (2 * Real.pi * r) * Real.sinh (k / 2)) := by
  wlog hk_pos : 0 < k generalizing k
  · have hk_neg : 0 < -k := by
      rcases lt_or_gt_of_ne hk with h | h
      · linarith
      · exact absurd h hk_pos
    have h1 := this (neg_ne_zero.mpr hk) hk_neg
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, neg_div, Real.sinh_neg] at h1
    simpa [div_neg, neg_div, neg_neg] using h1
  let φ : ℝ → ℝ := fun u => 1 / (1 + Real.exp (2 * Real.pi * u)) - if u < 0 then 1 else 0
  have hφ_odd : ∀ u ≠ 0, φ (-u) = -φ u := fun u hu => by
    unfold φ; by_cases h1 : -u < 0 <;> by_cases h2 : u < 0
    · linarith
    · rw [if_pos h1, if_neg h2, mul_neg, Real.exp_neg]; field_simp [(Real.exp_pos _).ne', (show 1 + Real.exp (2 * Real.pi * u) ≠ 0 by positivity)]; ring
    · rw [if_neg h1, if_pos h2, mul_neg, Real.exp_neg]; field_simp [(Real.exp_pos _).ne', (show 1 + Real.exp (2 * Real.pi * u) ≠ 0 by positivity)]; ring
    · exfalso; exact hu (le_antisymm (by linarith) (not_lt.mp h2))
  have hφ_bd : ∀ u : ℝ, |φ u| ≤ Real.exp (-2 * Real.pi * |u|) := fun u => by
    unfold φ; by_cases hu : u < 0
    · rw [if_pos hu, abs_of_neg hu,
        show 1 / (1 + Real.exp (2 * Real.pi * u)) - 1 = -Real.exp (2 * Real.pi * u) / (1 + Real.exp (2 * Real.pi * u)) by
          field_simp [(show 1 + Real.exp (2 * Real.pi * u) ≠ 0 by positivity)]; ring,
        abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
      exact (div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (2 * Real.pi * u)])).trans_eq (by congr 1; ring)
    · rw [if_neg hu, sub_zero, abs_of_nonneg (not_lt.mp hu), abs_of_pos (by positivity)]
      exact (div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) (by linarith)).trans_eq (by rw [one_div, ← Real.exp_neg]; congr 1; ring)
  have hφ_int : Integrable φ volume :=
    integrable_exp_neg_two_pi_abs.mono'
      (((continuous_const.div (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        fun u => (show 0 < 1 + Real.exp (2 * Real.pi * u) by positivity).ne').aestronglyMeasurable).sub
        (((aestronglyMeasurable_const (b := (1 : ℝ))).indicator (measurableSet_Iio (a := (0 : ℝ)))).congr
          (Eventually.of_forall fun u => by by_cases h : u < 0 <;> simp [Set.indicator, h])))
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hφ_bd u)
  have hpf : ∀ s : ℝ, 1 / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r)) =
      (1 / Real.sinh (2 * Real.pi * r)) * (φ (s - r) - φ (s + r) + Set.indicator (Ico (-r) r) (fun _ => (1 : ℝ)) s) := fun s => by
    have hstep : φ (s - r) - φ (s + r) + Set.indicator (Ico (-r) r) (fun _ => (1 : ℝ)) s =
        1 / (1 + Real.exp (2 * Real.pi * (s - r))) - 1 / (1 + Real.exp (2 * Real.pi * (s + r))) := by
      unfold φ; by_cases h1 : s < -r
      · rw [if_pos (by linarith), if_pos (by linarith), Set.indicator_of_notMem (fun h => not_lt_of_ge h.1 h1)]; ring
      · by_cases h2 : s < r
        · rw [if_pos (by linarith), if_neg (by linarith), Set.indicator_of_mem (show s ∈ Ico (-r) r from ⟨not_lt.mp h1, h2⟩)]; ring
        · rw [if_neg (by linarith), if_neg (by linarith), Set.indicator_of_notMem (fun h => h2 h.2)]; ring
    rw [hstep, Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg]
    have hsmr : Real.exp (2 * Real.pi * (s - r)) = Real.exp (2 * Real.pi * s) * (Real.exp (2 * Real.pi * r))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hspr : Real.exp (2 * Real.pi * (s + r)) = Real.exp (2 * Real.pi * s) * Real.exp (2 * Real.pi * r) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsmr, hspr]
    generalize hA_eq : Real.exp (2 * Real.pi * s) = A; generalize hB_eq : Real.exp (2 * Real.pi * r) = B
    have hA : 0 < A := hA_eq ▸ Real.exp_pos _; have hB : 0 < B := hB_eq ▸ Real.exp_pos _
    have hB1 : 1 < B := hB_eq ▸ Real.one_lt_exp_iff.mpr (by positivity)
    rw [show B - B⁻¹ = (B ^ 2 - 1) / B by field_simp [hB.ne'],
      show 1 + A * B⁻¹ = (B + A) / B by field_simp [hB.ne'],
      show (A + A⁻¹) / 2 + (B + B⁻¹) / 2 = (A * B + 1) * (A + B) / (2 * A * B) by field_simp [hA.ne', hB.ne']; ring]
    field_simp [hA.ne', hB.ne', (show B ^ 2 - 1 ≠ 0 by nlinarith), (show A * B + 1 ≠ 0 by positivity),
      (show A + B ≠ 0 by positivity), (show B + A ≠ 0 by positivity), (show 1 + A * B ≠ 0 by positivity)]; ring
  have hInt_cos_φ : ∀ c : ℝ, Integrable (fun s => Real.cos (k * s) * φ (s + c)) volume := fun c =>
    (hφ_int.comp_add_right c).abs.mono'
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul (hφ_int.comp_add_right c).aestronglyMeasurable)
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  have hInd_eq : (fun s => Real.cos (k * s) * Set.indicator (Ico (-r) r) (fun _ => (1 : ℝ)) s) = Set.indicator (Ico (-r) r) (fun s => Real.cos (k * s)) := by
    ext s; by_cases h : s ∈ Ico (-r) r <;> simp [h]
  have hInt_ind : Integrable (fun s => Real.cos (k * s) * Set.indicator (Ico (-r) r) (fun _ => (1 : ℝ)) s) volume := by
    rw [hInd_eq]; exact ((by fun_prop : Continuous fun s => Real.cos (k * s)).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have hI_ind : ∫ s : ℝ, Real.cos (k * s) * Set.indicator (Ico (-r) r) (fun _ => (1 : ℝ)) s = 2 * Real.sin (k * r) / k := by
    rw [hInd_eq, integral_indicator measurableSet_Ico, MeasureTheory.integral_Ico_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    have hd : ∀ x ∈ uIcc (-r) r, HasDerivAt (fun t => Real.sin (k * t) / k) (Real.cos (k * x)) x := fun x _ => by
      convert ((Real.hasDerivAt_sin (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)).div_const k using 1; field_simp [hk_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_neg, Real.sin_neg]; ring
  have hI_shift : ∀ c : ℝ, ∫ s : ℝ, Real.cos (k * s) * φ (s + c) = Real.sin (k * c) * (2 * ∫ u in Ioi (0 : ℝ), Real.sin (k * u) * φ u) := fun c => by
    have htr := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun s => Real.cos (k * s) * φ (s + c)) (-c)
    simp only [neg_add_cancel_right] at htr; rw [← htr]
    have hcos_exp : ∀ u : ℝ, Real.cos (k * (u + -c)) * φ u = Real.cos (k * c) * (Real.cos (k * u) * φ u) + Real.sin (k * c) * (Real.sin (k * u) * φ u) := fun u => by
      rw [show k * (u + -c) = k * u - k * c by ring, Real.cos_sub]; ring
    simp_rw [hcos_exp]
    have hc_int : Integrable (fun u => Real.cos (k * u) * φ u) volume := by simpa using hInt_cos_φ 0
    have hs_int : Integrable (fun u => Real.sin (k * u) * φ u) volume :=
      hφ_int.abs.mono' ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
    rw [integral_add (hc_int.const_mul _) (hs_int.const_mul _), integral_const_mul, integral_const_mul]
    have hae0 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
    have hodd : ∫ u : ℝ, Real.cos (k * u) * φ u = 0 := by
      have hn := MeasureTheory.integral_neg_eq_self (fun u => Real.cos (k * u) * φ u) (volume : Measure ℝ)
      have hae : (fun u => Real.cos (k * -u) * φ (-u)) =ᵐ[volume] fun u => -(Real.cos (k * u) * φ u) := by
        filter_upwards [hae0] with u hu; rw [mul_neg, Real.cos_neg, hφ_odd u hu]; ring
      rw [integral_congr_ae hae, integral_neg] at hn; linarith
    have heven : ∫ u : ℝ, Real.sin (k * u) * φ u = 2 * ∫ u in Ioi (0 : ℝ), Real.sin (k * u) * φ u := by
      have hn : ∫ u in (Ioi (0 : ℝ))ᶜ, Real.sin (k * u) * φ u = ∫ u in Ioi (0 : ℝ), Real.sin (k * u) * φ u := by
        rw [compl_Ioi, MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
          ← integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_neg_eq_self _ (volume : Measure ℝ)]
        refine integral_congr_ae ?_; filter_upwards [hae0] with u hu
        by_cases h : 0 < u
        · rw [Set.indicator_of_mem (show -u ∈ Iio (0 : ℝ) by simp [h]), Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from h), mul_neg, Real.sin_neg, hφ_odd u hu]; ring
        · rw [Set.indicator_of_notMem (show -u ∉ Iio (0 : ℝ) by simp; linarith), Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from h)]
      linarith [integral_add_compl (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi hs_int, hn]
    rw [hodd, mul_zero, zero_add, heven]
  have hI_sin_φ : ∫ u in Ioi (0 : ℝ), Real.sin (k * u) * φ u = -k * ((1 / Real.sinh (k / 2) - 2 / k) / (4 * k)) := by
    have hgeom : ∀ (N : ℕ) (u : ℝ), 0 < u →
        |∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)| ≤ Real.exp (-2 * Real.pi * u) := fun N u hu => by
      set q : ℝ := Real.exp (-2 * Real.pi * u)
      have hq0 : 0 < q := Real.exp_pos _; have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      have hsum_q : ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) = q * (1 - (-q) ^ N) / (1 + q) := by
        have hterm : ∀ m : ℕ, (-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) = q * (-q) ^ m := fun m => by
          dsimp only [q]
          rw [show (-Real.exp (-2 * Real.pi * u)) ^ m = (-1 : ℝ) ^ m * (Real.exp (-2 * Real.pi * u)) ^ m by rw [neg_eq_neg_one_mul, mul_pow],
            ← Real.exp_nat_mul]; push_cast; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        simp_rw [hterm, ← Finset.mul_sum]; rw [geom_sum_eq (by linarith : -q ≠ 1)]
        field_simp [(show 0 < 1 + q by linarith).ne', (show -q - 1 ≠ 0 by linarith)]; ring
      rw [hsum_q, abs_div, abs_mul, abs_of_pos hq0, abs_of_pos (show 0 < 1 + q by linarith)]
      have h1 : |1 - (-q) ^ N| ≤ 1 + q := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp; linarith
        · refine (abs_sub _ _).trans ?_; rw [abs_one, abs_pow, abs_neg, abs_of_pos hq0]
          have : q ^ N ≤ q := by simpa using pow_le_pow_of_le_one hq0.le hq1.le hN
          linarith
      exact (div_le_iff₀ (show 0 < 1 + q by linarith)).mpr (by nlinarith)
    have hpt_lim : ∀ u > 0, Tendsto (fun N : ℕ => Real.sin (k * u) * ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u))
        atTop (𝓝 (Real.sin (k * u) * φ u)) := fun u hu => by
      refine Tendsto.const_mul (Real.sin (k * u)) ?_
      set q : ℝ := Real.exp (-2 * Real.pi * u)
      have hq0 : 0 < q := Real.exp_pos _; have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      have hhas : HasSum (fun m : ℕ => q * (-q) ^ m) (q / (1 + q)) := by
        have h := (hasSum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos hq0]; exact hq1)).mul_left q
        rwa [sub_neg_eq_add, ← div_eq_mul_inv] at h
      have hφ_eq : φ u = q / (1 + q) := by
        unfold φ; rw [if_neg (not_lt.mpr hu.le), sub_zero]; dsimp only [q]
        set E : ℝ := Real.exp (2 * Real.pi * u); have hE : 0 < E := Real.exp_pos _
        rw [show Real.exp (-2 * Real.pi * u) = E⁻¹ by dsimp only [E]; rw [← Real.exp_neg]; congr 1; ring]
        field_simp [hE.ne', (show 0 < 1 + E by positivity).ne', (show 0 < 1 + E⁻¹ by positivity).ne']; ring
      rw [hφ_eq]; refine hhas.tendsto_sum_nat.congr fun N => Finset.sum_congr rfl fun m _ => ?_
      dsimp only [q]
      rw [show (-Real.exp (-2 * Real.pi * u)) ^ m = (-1 : ℝ) ^ m * (Real.exp (-2 * Real.pi * u)) ^ m by rw [neg_eq_neg_one_mul, mul_pow],
        ← Real.exp_nat_mul]; push_cast; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun u => Real.exp (-2 * Real.pi * u))
      (fun N => (by fun_prop : Continuous _).aestronglyMeasurable) (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0)
      (fun N => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hgeom N u hu)))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt_lim))
    have hterm_int : ∀ m : ℕ, ∫ u in Ioi (0 : ℝ), Real.sin (k * u) * ((-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)) =
        -k * ((-1 : ℝ) ^ (m + 1) / (k ^ 2 + 4 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := fun m => by
      set a : ℝ := 2 * Real.pi * ((m + 1 : ℕ) : ℝ); have ha : 0 < a := by positivity
      have h_ev : ∫ u in Ioi (0 : ℝ), Real.sin (k * u) * Real.exp (-a * u) = k / (k ^ 2 + a ^ 2) := by
        have hint : IntegrableOn (fun u => Real.sin (k * u) * Real.exp (-a * u)) (Ioi 0) volume :=
          (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).mono' (by fun_prop : Continuous _).aestronglyMeasurable
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u _ => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)))
        have hftc : ∀ R ≥ 0, ∫ u in (0 : ℝ)..R, Real.sin (k * u) * Real.exp (-a * u) =
            k / (k ^ 2 + a ^ 2) - Real.exp (-a * R) * (a * Real.sin (k * R) + k * Real.cos (k * R)) / (k ^ 2 + a ^ 2) := fun R _ => by
          have hd : ∀ u ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t => -(Real.exp (-a * t) * (a * Real.sin (k * t) + k * Real.cos (k * t)) / (k ^ 2 + a ^ 2)))
              (Real.sin (k * u) * Real.exp (-a * u)) u := fun u _ => by
            have h1 : HasDerivAt (fun t => Real.exp (-a * t)) (-a * Real.exp (-a * u)) u := by
              have h0 : HasDerivAt (fun t => -a * t) (-a) u := by simpa using (hasDerivAt_id u).const_mul (-a)
              convert h0.exp using 1; ring
            have h2 : HasDerivAt (fun t => a * Real.sin (k * t) + k * Real.cos (k * t)) (a * k * Real.cos (k * u) - k ^ 2 * Real.sin (k * u)) u := by
              convert (((Real.hasDerivAt_sin (k * u)).comp u (by simpa using (hasDerivAt_id u).const_mul k)).const_mul a).add
                (((Real.hasDerivAt_cos (k * u)).comp u (by simpa using (hasDerivAt_id u).const_mul k)).const_mul k) using 1; ring
            convert ((h1.mul h2).div_const (k ^ 2 + a ^ 2)).neg using 1; field_simp [(show k ^ 2 + a ^ 2 ≠ 0 by positivity)]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]; simp [Real.sin_zero, Real.cos_zero, Real.exp_zero]; ring
        have hrem : Tendsto (fun R : ℝ => Real.exp (-a * R) * (a * Real.sin (k * R) + k * Real.cos (k * R)) / (k ^ 2 + a ^ 2)) atTop (𝓝 0) :=
          squeeze_zero_norm' (a := fun R => ((a + k) / (k ^ 2 + a ^ 2)) * Real.exp (-a * R))
            (Eventually.of_forall fun R => by
              have hka : 0 < k ^ 2 + a ^ 2 := by positivity
              rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hka]
              have htr : |a * Real.sin (k * R) + k * Real.cos (k * R)| ≤ a + k :=
                (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (Real.abs_sin_le_one _))
                  (by rw [abs_mul, abs_of_pos hk_pos]; exact mul_le_of_le_one_right hk_pos.le (Real.abs_cos_le_one _)))
              exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le) hka.le).trans_eq (by ring))
            (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -a < 0))).const_mul ((a + k) / (k ^ 2 + a ^ 2)))
        exact tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id).congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => hftc R hR)) (by simpa using (tendsto_const_nhds (x := k / (k ^ 2 + a ^ 2))).sub hrem)
      rw [show (fun u => Real.sin (k * u) * ((-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u))) =
          fun u => (-1 : ℝ) ^ m * (Real.sin (k * u) * Real.exp (-a * u)) by
            ext u; rw [show -2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u = -a * u by dsimp only [a]; ring]; ring,
        integral_const_mul, h_ev, pow_succ]; dsimp only [a]; ring
    have hsum_eq : ∀ N : ℕ, ∫ u in Ioi (0 : ℝ), Real.sin (k * u) * ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) =
        ∑ m ∈ Finset.range N, -k * ((-1 : ℝ) ^ (m + 1) / (k ^ 2 + 4 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := fun N => by
      simp_rw [Finset.mul_sum]
      rw [integral_finset_sum _ fun m _ => ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < 2 * Real.pi * ((m + 1 : ℕ) : ℝ))) 0)).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _),
            show -2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u = -(2 * Real.pi * ((m + 1 : ℕ) : ℝ)) * u by ring]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)))]
      exact Finset.sum_congr rfl fun m _ => hterm_int m
    rw [show (fun N => ∫ u in Ioi (0 : ℝ), Real.sin (k * u) * ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)) =
        fun N => ∑ m ∈ Finset.range N, -k * ((-1 : ℝ) ^ (m + 1) / (k ^ 2 + 4 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) from funext hsum_eq] at hdct
    exact tendsto_nhds_unique hdct ((inv_sinh_half_hasSum hk_pos).mul_left (-k)).tendsto_sum_nat
  have hrew : ∀ s : ℝ, Real.cos (k * s) / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r)) =
      (1 / Real.sinh (2 * Real.pi * r)) * ((Real.cos (k * s) * φ (s + -r) - Real.cos (k * s) * φ (s + r)) +
        Real.cos (k * s) * Set.indicator (Ico (-r) r) (fun _ => (1 : ℝ)) s) := fun s => by
    rw [div_eq_mul_inv, ← one_div, hpf s, show s - r = s + -r by ring]; ring
  have hsub_int : Integrable (fun s => Real.cos (k * s) * φ (s + -r) - Real.cos (k * s) * φ (s + r)) volume :=
    (hInt_cos_φ (-r)).sub (hInt_cos_φ r)
  simp_rw [hrew]; rw [integral_const_mul, integral_add hsub_int hInt_ind,
    integral_sub (hInt_cos_φ (-r)) (hInt_cos_φ r), hI_shift (-r), hI_shift r, hI_ind, hI_sin_φ, mul_neg, Real.sin_neg]
  field_simp [hk_pos.ne', (Real.sinh_pos_iff.mpr (half_pos hk_pos)).ne', (Real.sinh_pos_iff.mpr (show 0 < 2 * Real.pi * r by positivity)).ne']; ring

private lemma markedCosTransform_one {C p q : ℝ} (hC : 0 < C) (hp : 0 < p) (hq : 0 < q) (b : ℝ) :
    (1 / Real.pi) * ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * (Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s) =
      ReplicaDirac.jtTrumpet C (p + q) b * (1 / (2 * Real.pi)) *
        (gaussExpectH (b * q / (p + q)) (Real.sqrt (p * q / (C * (p + q)))) / q) := by
    have hexp_rep : ∀ s : ℝ, Real.exp (-p * diracEnergyS C s) = ∫ u : ℝ, Real.cos (u * s) * ReplicaDirac.jtTrumpet C p u := fun s => by
      unfold ReplicaDirac.jtTrumpet
      rw [show (fun u => Real.cos (u * s) * (Real.sqrt (C / (2 * Real.pi * p)) * Real.exp (-C * u ^ 2 / (2 * p)))) =
          fun u => Real.sqrt (C / (2 * Real.pi * p)) * (Real.cos (s * u) * Real.exp (-(C / (2 * p)) * u ^ 2)) by
            ext u; rw [mul_comm u s, show -C * u ^ 2 / (2 * p) = -(C / (2 * p)) * u ^ 2 by ring]; ring,
        integral_const_mul, gaussian_cos_integral_univ (show 0 < C / (2 * p) by positivity) s, ← mul_assoc, ← Real.sqrt_mul (by positivity),
        show C / (2 * Real.pi * p) * (Real.pi / (C / (2 * p))) = 1 by field_simp [hC.ne', hp.ne', Real.pi_pos.ne'], Real.sqrt_one, one_mul]
      unfold diracEnergyS; congr 1; field_simp [hC.ne', hp.ne']; ring
    have hdom_u : Integrable (fun u : ℝ => ReplicaDirac.jtTrumpet C p u) volume :=
      ((integrable_exp_neg_mul_sq (show 0 < C / (2 * p) by positivity)).const_mul (Real.sqrt (C / (2 * Real.pi * p)))).congr
        (Eventually.of_forall fun u => by dsimp only; unfold ReplicaDirac.jtTrumpet; rw [show -(C / (2 * p)) * u ^ 2 = -C * u ^ 2 / (2 * p) by ring])
    have hstep1 : ∀ r > 0, ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r =
        (Real.pi / (4 * C)) * ∫ k : ℝ, ReplicaDirac.jtTrumpet C p (b - k) * (Real.sin (k * r) / (Real.sinh (2 * Real.pi * r) * Real.sinh (k / 2))) := fun r hr => by
      have hfull_s : ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r =
          (1 / 2) * ∫ s : ℝ, Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r := by
        have hint_s : Integrable (fun s : ℝ => Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r) volume :=
          ((integrable_exp_neg_mul_sq (show 0 < p / (2 * C) by positivity)).const_mul (Real.pi / (4 * C))).mono'
            (((by unfold diracEnergyS; fun_prop : Continuous fun s => Real.cos (b * s) * Real.exp (-p * diracEnergyS C s)).mul
              ((continuous_diracBareKernelS hC).comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable (Eventually.of_forall fun s => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (diracBareKernelS_pos hC s r)]
              exact (mul_le_mul (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one (b * s)))
                (diracBareKernelS_le hC s r) (diracBareKernelS_pos hC s r).le (Real.exp_pos _).le).trans_eq (by
                  unfold diracEnergyS; rw [show -(p / (2 * C)) * s ^ 2 = -p * (s ^ 2 / (2 * C)) by ring]; ring))
        have hneg : ∫ s in (Ioi (0 : ℝ))ᶜ, Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r =
            ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r := by
          rw [compl_Ioi, MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
            ← integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_neg_eq_self _ (volume : Measure ℝ)]
          congr 1; ext s; by_cases hs : 0 < s
          · simp [Set.indicator, hs, show -s < 0 by linarith, Real.cos_neg, diracEnergyS, diracBareKernelS, Real.cosh_neg]
          · simp [Set.indicator, hs, show ¬ -s < 0 by linarith]
        linarith [integral_add_compl (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi hint_s, hneg]
      rw [hfull_s]
      have hFub_su : Integrable (fun q : ℝ × ℝ => Real.cos (b * q.1) * Real.cos (q.2 * q.1) * ReplicaDirac.jtTrumpet C p q.2 * diracBareKernelS C q.1 r)
          (volume.prod volume) :=
        ((integrable_diracBareKernelS_left hC r).mul_prod hdom_u).mono'
          (((by unfold ReplicaDirac.jtTrumpet; fun_prop : Continuous fun q : ℝ × ℝ => Real.cos (b * q.1) * Real.cos (q.2 * q.1) * ReplicaDirac.jtTrumpet C p q.2).mul
            ((continuous_diracBareKernelS hC).comp (continuous_fst.prodMk continuous_const)))).aestronglyMeasurable (Eventually.of_forall fun q => by
            have hT_nn : 0 ≤ ReplicaDirac.jtTrumpet C p q.2 := by unfold ReplicaDirac.jtTrumpet; positivity
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hT_nn, abs_of_pos (diracBareKernelS_pos hC q.1 r)]
            have h1 : |Real.cos (b * q.1)| * |Real.cos (q.2 * q.1)| ≤ 1 := by
              nlinarith [Real.abs_cos_le_one (b * q.1), Real.abs_cos_le_one (q.2 * q.1), abs_nonneg (Real.cos (b * q.1)), abs_nonneg (Real.cos (q.2 * q.1))]
            have h2 := mul_le_of_le_one_left (mul_nonneg hT_nn (diracBareKernelS_pos hC q.1 r).le) h1; linarith)
      have hrew_s : ∫ s : ℝ, Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r =
          ∫ u : ℝ, ReplicaDirac.jtTrumpet C p u * ∫ s : ℝ, Real.cos (b * s) * Real.cos (u * s) * diracBareKernelS C s r := by
        rw [show (fun s => Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r) =
            fun s => ∫ u : ℝ, Real.cos (b * s) * Real.cos (u * s) * ReplicaDirac.jtTrumpet C p u * diracBareKernelS C s r by
          ext s; rw [hexp_rep s, ← integral_const_mul, ← integral_mul_const]; exact integral_congr_ae (Eventually.of_forall fun u => by ring),
          MeasureTheory.integral_integral_swap hFub_su]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_); dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun s => by ring)
      rw [hrew_s]
      have hcos_prod : ∀ u : ℝ, ∫ s : ℝ, Real.cos (b * s) * Real.cos (u * s) * diracBareKernelS C s r =
          (1 / 2) * (∫ s : ℝ, Real.cos ((b - u) * s) * diracBareKernelS C s r) + (1 / 2) * (∫ s : ℝ, Real.cos ((b + u) * s) * diracBareKernelS C s r) := fun u => by
        have hint_c : ∀ ω : ℝ, Integrable (fun s => Real.cos (ω * s) * diracBareKernelS C s r) volume := fun ω =>
          (integrable_diracBareKernelS_left hC r).mono'
            ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul ((continuous_diracBareKernelS hC).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
            (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diracBareKernelS_pos hC s r)]; exact mul_le_of_le_one_left (diracBareKernelS_pos hC s r).le (Real.abs_cos_le_one _))
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint_c _).const_mul _) ((hint_c _).const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun s => by dsimp only; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring)
      simp_rw [hcos_prod]
      have hI_u_int : ∀ {sgn : ℝ} (_ : sgn ≠ 0), Integrable (fun u : ℝ => ReplicaDirac.jtTrumpet C p u * ∫ s : ℝ, Real.cos ((b + sgn * u) * s) * diracBareKernelS C s r) volume := fun {sgn} hs0 => by
        refine (hdom_u.mul_const (Real.pi / (2 * C) * (2 * r / Real.sinh (2 * Real.pi * r)))).mono'
          ((by unfold ReplicaDirac.jtTrumpet; fun_prop : Continuous _).aestronglyMeasurable.mul
            (((by fun_prop : Continuous fun q : ℝ × ℝ => Real.cos ((b + sgn * q.1) * q.2)).mul
              ((continuous_diracBareKernelS hC).comp (continuous_snd.prodMk continuous_const))).aestronglyMeasurable.integral_prod_right')) ?_
        have hnull : volume {u : ℝ | ¬ (b + sgn * u ≠ 0)} = 0 :=
          measure_mono_null (fun u hu => by rw [Set.mem_setOf_eq, not_not] at hu; rw [Set.mem_singleton_iff]; field_simp [hs0]; linarith) (measure_singleton (-b / sgn))
        filter_upwards [ae_iff.mpr hnull] with u (hne : b + sgn * u ≠ 0)
        have hev : ∫ s : ℝ, Real.cos ((b + sgn * u) * s) * diracBareKernelS C s r =
            (Real.pi / (2 * C)) * (Real.sin ((b + sgn * u) * r) / (Real.sinh (2 * Real.pi * r) * Real.sinh ((b + sgn * u) / 2))) := by
          unfold diracBareKernelS
          rw [show (fun s => Real.cos ((b + sgn * u) * s) * (Real.pi / (2 * C * (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r))))) =
              fun s => (Real.pi / (2 * C)) * (Real.cos ((b + sgn * u) * s) / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r))) by
              ext s; field_simp [hC.ne', (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'],
            integral_const_mul, cosh_add_cosh_cos_integral hr hne]
        have hT_nn : 0 ≤ ReplicaDirac.jtTrumpet C p u := by unfold ReplicaDirac.jtTrumpet; positivity
        rw [hev, Real.norm_eq_abs, abs_mul, abs_of_nonneg hT_nn]
        refine mul_le_mul_of_nonneg_left ?_ hT_nn
        rw [abs_mul, abs_of_pos (by positivity)]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsh_r : 0 < Real.sinh (2 * Real.pi * r) := Real.sinh_pos_iff.mpr (by positivity)
        have hsin_le : |Real.sin ((b + sgn * u) * r)| ≤ |b + sgn * u| * r := by simpa [abs_mul, abs_of_pos hr] using Real.abs_sin_le_abs (x := (b + sgn * u) * r)
        have hsh_ge : |b + sgn * u| / 2 ≤ |Real.sinh ((b + sgn * u) / 2)| := by
          rw [abs_sinh_eq, abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
          have := hFunc_le_one |b + sgn * u|; unfold hFunc at this; rw [if_neg (abs_ne_zero.mpr hne)] at this
          have hsh_p : 0 < Real.sinh (|b + sgn * u| / 2) := Real.sinh_pos_iff.mpr (half_pos (abs_pos.mpr hne))
          linarith [(div_le_one (by positivity)).mp this]
        rw [abs_div, abs_mul, abs_of_pos hsh_r]
        exact (div_le_div₀ (by positivity) hsin_le (mul_pos hsh_r (half_pos (abs_pos.mpr hne)))
          (mul_le_mul_of_nonneg_left hsh_ge hsh_r.le)).trans_eq (by field_simp [(abs_pos.mpr hne).ne', hsh_r.ne'])
      have h1 : (fun u => ReplicaDirac.jtTrumpet C p u * ((1 / 2) * (∫ s : ℝ, Real.cos ((b - u) * s) * diracBareKernelS C s r) +
            (1 / 2) * (∫ s : ℝ, Real.cos ((b + u) * s) * diracBareKernelS C s r))) =
          fun u => (1 / 2) * (ReplicaDirac.jtTrumpet C p u * ∫ s : ℝ, Real.cos ((b + (-1) * u) * s) * diracBareKernelS C s r) +
            (1 / 2) * (ReplicaDirac.jtTrumpet C p u * ∫ s : ℝ, Real.cos ((b + 1 * u) * s) * diracBareKernelS C s r) := by
        ext u; rw [show b + (-1) * u = b - u by ring, show b + 1 * u = b + u by ring]; ring
      rw [h1, integral_add ((hI_u_int (by norm_num : (-1 : ℝ) ≠ 0)).const_mul _) ((hI_u_int one_ne_zero).const_mul _), integral_const_mul, integral_const_mul]
      have hneg_eq : ∫ u : ℝ, ReplicaDirac.jtTrumpet C p u * ∫ s : ℝ, Real.cos ((b + 1 * u) * s) * diracBareKernelS C s r =
          ∫ u : ℝ, ReplicaDirac.jtTrumpet C p u * ∫ s : ℝ, Real.cos ((b + (-1) * u) * s) * diracBareKernelS C s r := by
        rw [← MeasureTheory.integral_neg_eq_self _ (volume : Measure ℝ)]
        exact integral_congr_ae (Eventually.of_forall fun u => by unfold ReplicaDirac.jtTrumpet; simp only [neg_sq]; congr 2; ext s; congr 2; ring)
      set I₁ : ℝ := ∫ u : ℝ, ReplicaDirac.jtTrumpet C p u * ∫ s : ℝ, Real.cos ((b + (-1) * u) * s) * diracBareKernelS C s r
      rw [hneg_eq, show (1 / 2) * ((1 / 2) * I₁ + (1 / 2) * I₁) = (1 / 2) * I₁ by ring]
      have hsub_k := MeasureTheory.integral_sub_left_eq_self (fun k => ReplicaDirac.jtTrumpet C p (b - k) * ∫ s : ℝ, Real.cos (k * s) * diracBareKernelS C s r) (volume : Measure ℝ) b
      simp only [sub_sub_cancel] at hsub_k
      rw [show (1 / 2) * I₁ = (1 / 2) * ∫ k : ℝ, ReplicaDirac.jtTrumpet C p (b - k) * ∫ s : ℝ, Real.cos (k * s) * diracBareKernelS C s r by
        congr 1; dsimp only [I₁]; rw [← hsub_k]
        exact integral_congr_ae (Eventually.of_forall fun u => by
          dsimp only; congr 1; exact integral_congr_ae (Eventually.of_forall fun s => by rw [show b + (-1) * u = b - u by ring])),
        show Real.pi / (4 * C) = (1 / 2) * (Real.pi / (2 * C)) by ring, mul_assoc]; congr 1
      rw [← integral_const_mul]
      have hae0 : ∀ᵐ k : ℝ, k ≠ 0 := by simp [ae_iff, measure_singleton]
      refine integral_congr_ae ?_; filter_upwards [hae0] with k hk
      unfold diracBareKernelS
      rw [show (fun s => Real.cos (k * s) * (Real.pi / (2 * C * (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r))))) =
          fun s => (Real.pi / (2 * C)) * (Real.cos (k * s) / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r))) by
          ext s; field_simp [hC.ne', (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'],
        integral_const_mul, cosh_add_cosh_cos_integral hr hk]; ring
    have hFub_sr : Integrable (fun w : ℝ × ℝ => Real.cos (b * w.1) * Real.exp (-p * diracEnergyS C w.1) *
        (diracRhoS w.2 * diracBareKernelS C w.1 w.2 * Real.exp (-q * diracEnergyS C w.2))) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine ((((integrable_exp_neg_mul_sq (show 0 < p / (2 * C) by positivity)).integrableOn).mul_prod (integrableOn_diracRhoS_exp hC hq)).const_mul (Real.pi / (4 * C))).mono'
        (((by unfold diracEnergyS; fun_prop : Continuous fun w : ℝ × ℝ => Real.cos (b * w.1) * Real.exp (-p * diracEnergyS C w.1)).mul
          (((continuous_diracRhoS.comp continuous_snd).mul (continuous_diracBareKernelS hC)).mul
            (by unfold diracEnergyS; fun_prop : Continuous fun w : ℝ × ℝ => Real.exp (-q * diracEnergyS C w.2)))).aestronglyMeasurable) ?_
      rw [Measure.prod_restrict]; filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (diracRhoS_nonneg hw.2.le),
        abs_of_pos (diracBareKernelS_pos hC w.1 w.2), abs_of_pos (Real.exp_pos _)]
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_of_le_one_left (Real.exp_pos (-p * diracEnergyS C w.1)).le (Real.abs_cos_le_one (b * w.1)))
        (diracBareKernelS_le hC w.1 w.2) (diracBareKernelS_pos hC w.1 w.2).le (Real.exp_pos (-p * diracEnergyS C w.1)).le)
        (mul_nonneg (diracRhoS_nonneg hw.2.le) (Real.exp_pos (-q * diracEnergyS C w.2)).le)
      rw [show -p * diracEnergyS C w.1 = -(p / (2 * C)) * w.1 ^ 2 by unfold diracEnergyS; ring] at h3 ⊢; linarith
    have hswap1 : ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * (Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s) =
        ∫ r in Ioi (0 : ℝ), diracRhoS r * Real.exp (-q * diracEnergyS C r) *
          ∫ s in Ioi (0 : ℝ), Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r := by
      rw [show (fun s => Real.cos (b * s) * (Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s)) =
          fun s => ∫ r in Ioi (0 : ℝ), Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * (diracRhoS r * diracBareKernelS C s r * Real.exp (-q * diracEnergyS C r)) by
        ext s; unfold diracPartnerQ; rw [← integral_const_mul, ← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring,
        MeasureTheory.integral_integral_swap hFub_sr]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_; rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
    rw [hswap1]
    have hcongr_r : ∫ r in Ioi (0 : ℝ), diracRhoS r * Real.exp (-q * diracEnergyS C r) *
          (∫ s in Ioi (0 : ℝ), Real.cos (b * s) * Real.exp (-p * diracEnergyS C s) * diracBareKernelS C s r) =
        (1 / (4 * Real.pi * C)) * ∫ r in Ioi (0 : ℝ), ∫ k : ℝ,
          ReplicaDirac.jtTrumpet C p (b - k) * (r * Real.sin (k * r) * Real.exp (-q * diracEnergyS C r) / Real.sinh (k / 2)) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      rw [hstep1 r hr, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      unfold diracRhoS; field_simp [Real.pi_pos.ne', hC.ne', (Real.sinh_pos_iff.mpr (show 0 < 2 * Real.pi * r by positivity)).ne']
    rw [hcongr_r]
    have hFub_rk : Integrable (fun w : ℝ × ℝ =>
        ReplicaDirac.jtTrumpet C p (b - w.2) * (w.1 * Real.sin (w.2 * w.1) * Real.exp (-q * diracEnergyS C w.1) / Real.sinh (w.2 / 2)))
        ((volume.restrict (Ioi 0)).prod volume) := by
      have hdom_r : IntegrableOn (fun r : ℝ => 2 * r ^ 2 * Real.exp (-(q / (2 * C)) * r ^ 2)) (Ioi 0) volume :=
        ((integrable_rpow_mul_exp_neg_mul_sq (show 0 < q / (2 * C) by positivity) (by norm_num : (-1 : ℝ) < 2)).const_mul 2).integrableOn.congr_fun
          (fun r _ => by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring) measurableSet_Ioi
      have hdom_k : Integrable (fun k : ℝ => ReplicaDirac.jtTrumpet C p (b - k)) volume := hdom_u.comp_sub_left b
      refine (hdom_r.mul_prod hdom_k).mono' (by unfold ReplicaDirac.jtTrumpet diracEnergyS; fun_prop : Measurable _).aestronglyMeasurable ?_
      have hae_prod : ∀ᵐ w : ℝ × ℝ ∂((volume.restrict (Ioi 0)).prod volume), w ∈ Ioi (0 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ) := by
        have hae0 : ∀ᵐ k : ℝ, k ≠ 0 := by simp [ae_iff, measure_singleton]
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod (measurableSet_singleton (0 : ℝ)).compl)).mpr
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        filter_upwards [hae0] with k hk; exact ⟨hr, hk⟩
      filter_upwards [hae_prod] with w ⟨(hr : 0 < w.1), (hk : w.2 ≠ 0)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold ReplicaDirac.jtTrumpet; positivity), abs_div, abs_mul, abs_mul,
        abs_of_pos hr, abs_of_pos (Real.exp_pos _), mul_comm (ReplicaDirac.jtTrumpet C p (b - w.2))]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold ReplicaDirac.jtTrumpet; positivity)
      have hsin_le : |Real.sin (w.2 * w.1)| ≤ |w.2| * w.1 := by simpa [abs_mul, abs_of_pos hr] using Real.abs_sin_le_abs (x := w.2 * w.1)
      have hsh_ge : |w.2| / 2 ≤ |Real.sinh (w.2 / 2)| := by
        rw [abs_sinh_eq, abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
        have := hFunc_le_one |w.2|; unfold hFunc at this; rw [if_neg (abs_ne_zero.mpr hk)] at this
        have hsh_p : 0 < Real.sinh (|w.2| / 2) := Real.sinh_pos_iff.mpr (half_pos (abs_pos.mpr hk))
        linarith [(div_le_one (by positivity)).mp this]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_le hr.le) (Real.exp_pos _).le)
        (half_pos (abs_pos.mpr hk)) hsh_ge).trans_eq (by unfold diracEnergyS; field_simp [(abs_pos.mpr hk).ne'])
    rw [MeasureTheory.integral_integral_swap hFub_rk]
    have hr_eval : ∀ k ≠ 0, ∫ r in Ioi (0 : ℝ), ReplicaDirac.jtTrumpet C p (b - k) * (r * Real.sin (k * r) * Real.exp (-q * diracEnergyS C r) / Real.sinh (k / 2)) =
        (2 * Real.pi * C / q) * (ReplicaDirac.jtTrumpet C p (b - k) * ReplicaDirac.jtTrumpet C q k * hFunc k) := fun k hk => by
      rw [show (∫ r in Ioi (0 : ℝ), ReplicaDirac.jtTrumpet C p (b - k) * (r * Real.sin (k * r) * Real.exp (-q * diracEnergyS C r) / Real.sinh (k / 2))) =
          (ReplicaDirac.jtTrumpet C p (b - k) / Real.sinh (k / 2)) * (-(C / q) * ∫ r in Ioi (0 : ℝ), Real.sin (k * r) * canonHeatDeriv C q r) by
        rw [← integral_const_mul, ← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by unfold canonHeatDeriv; field_simp [hC.ne', hq.ne']]
      have hs_eq : ∫ r in Ioi (0 : ℝ), Real.sin (k * r) * canonHeatDeriv C q r = -k * Real.pi * ReplicaDirac.jtTrumpet C q k := by
        have h1 := sineTransform_canonHeatDeriv hC hq k; unfold sineTransform at h1
        have hsq : Real.sqrt (2 / Real.pi) * Real.pi = Real.sqrt (2 * Real.pi) := by
          calc Real.sqrt (2 / Real.pi) * Real.pi = Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi ^ 2) := by rw [Real.sqrt_sq Real.pi_pos.le]
            _ = Real.sqrt (2 / Real.pi * Real.pi ^ 2) := (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt (2 * Real.pi) := by congr 1; field_simp [Real.pi_pos.ne']
        exact mul_left_cancel₀ (a := Real.sqrt (2 / Real.pi)) (Real.sqrt_pos.mpr (by positivity)).ne' (by rw [h1, ← hsq]; ring)
      rw [hs_eq]; unfold hFunc; rw [if_neg hk]
      have hsh_ne : Real.sinh (k / 2) ≠ 0 := (lt_or_gt_of_ne hk).elim (fun h => (Real.sinh_neg_iff.mpr (by linarith)).ne) (fun h => (Real.sinh_pos_iff.mpr (half_pos h)).ne')
      field_simp [hC.ne', hq.ne', hsh_ne]
    rw [show (∫ k : ℝ, ∫ r in Ioi (0 : ℝ), ReplicaDirac.jtTrumpet C p (b - k) * (r * Real.sin (k * r) * Real.exp (-q * diracEnergyS C r) / Real.sinh (k / 2))) =
        (2 * Real.pi * C / q) * ∫ k : ℝ, ReplicaDirac.jtTrumpet C p (b - k) * ReplicaDirac.jtTrumpet C q k * hFunc k by
      rw [← integral_const_mul]
      have hae0 : ∀ᵐ k : ℝ, k ≠ 0 := by simp [ae_iff, measure_singleton]
      refine integral_congr_ae ?_; filter_upwards [hae0] with k hk; exact hr_eval k hk]
    set B : ℝ := p + q; have hB : 0 < B := add_pos hp hq
    set μ : ℝ := b * q / B; set σ : ℝ := Real.sqrt (p * q / (C * B))
    have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity); have hσ2 : σ ^ 2 = p * q / (C * B) := Real.sq_sqrt (by positivity)
    have hgauss_prod : ∀ k : ℝ, ReplicaDirac.jtTrumpet C p (b - k) * ReplicaDirac.jtTrumpet C q k =
        ReplicaDirac.jtTrumpet C B b * (σ⁻¹ * stdNormalPDF ((k - μ) / σ)) := fun k => by
      unfold ReplicaDirac.jtTrumpet stdNormalPDF
      have hexp_sq : -C * (b - k) ^ 2 / (2 * p) + -C * k ^ 2 / (2 * q) = -C * b ^ 2 / (2 * B) + -((k - μ) / σ) ^ 2 / 2 := by
        rw [div_pow, hσ2]; dsimp only [μ, B]; field_simp [hC.ne', hp.ne', hq.ne', hB.ne']; ring
      have hpref : Real.sqrt (C / (2 * Real.pi * p)) * Real.sqrt (C / (2 * Real.pi * q)) = Real.sqrt (C / (2 * Real.pi * B)) * (σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) := by
        dsimp only [σ]
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; dsimp only [B]; field_simp [hC.ne', hp.ne', hq.ne', hB.ne', Real.pi_pos.ne']
      calc Real.sqrt (C / (2 * Real.pi * p)) * Real.exp (-C * (b - k) ^ 2 / (2 * p)) * (Real.sqrt (C / (2 * Real.pi * q)) * Real.exp (-C * k ^ 2 / (2 * q)))
          = (Real.sqrt (C / (2 * Real.pi * p)) * Real.sqrt (C / (2 * Real.pi * q))) * Real.exp (-C * (b - k) ^ 2 / (2 * p) + -C * k ^ 2 / (2 * q)) := by rw [Real.exp_add]; ring
        _ = (Real.sqrt (C / (2 * Real.pi * B)) * (σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)) * Real.exp (-C * b ^ 2 / (2 * B) + -((k - μ) / σ) ^ 2 / 2) := by rw [hpref, hexp_sq]
        _ = _ := by rw [Real.exp_add]; ring
    have hconv : ∫ k : ℝ, ReplicaDirac.jtTrumpet C p (b - k) * ReplicaDirac.jtTrumpet C q k * hFunc k = ReplicaDirac.jtTrumpet C B b * gaussExpectH μ σ := by
      have hstep : ∫ k : ℝ, ReplicaDirac.jtTrumpet C p (b - k) * ReplicaDirac.jtTrumpet C q k * hFunc k =
          ReplicaDirac.jtTrumpet C B b * (σ⁻¹ * ∫ k : ℝ, stdNormalPDF ((k - μ) / σ) * hFunc k) := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun k => by dsimp only; rw [hgauss_prod k]; ring)
      have hinner : σ⁻¹ * ∫ k : ℝ, stdNormalPDF ((k - μ) / σ) * hFunc k = gaussExpectH μ σ := by
        unfold gaussExpectH
        have hsh := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun k : ℝ => stdNormalPDF ((k - μ) / σ) * hFunc k) μ
        simp only [add_sub_cancel_right] at hsh
        have hsc := Measure.integral_comp_mul_left (fun t : ℝ => stdNormalPDF (t / σ) * hFunc (t + μ)) σ
        simp only [abs_inv, abs_of_pos hσ, smul_eq_mul] at hsc
        rw [← hsh, ← hsc]
        exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [mul_div_cancel_left₀ _ hσ.ne', add_comm (σ * z) μ, mul_comm])
      rw [hstep, hinner]
    rw [hconv]; dsimp only [B, μ, σ]; field_simp [Real.pi_pos.ne', hC.ne', hq.ne']; ring

/-- **Exact Marked Fourier Kernel Identity (`M_co,C = primMarkedKernel`):**
`(1/π) ∫₀^∞ cos(b s) (e^{-S E_s} Q_T(s) + e^{-T E_s} Q_S(s)) ds = primMarkedKernel C b S T`. -/
theorem markedCosTransform_eq_primMarkedKernel {C S T : ℝ} (hC : 0 < C) (hS : 0 < S) (hT : 0 < T) (b : ℝ) :
    (1 / Real.pi) * ∫ s in Ioi (0 : ℝ), Real.cos (b * s) *
      (Real.exp (-S * diracEnergyS C s) * diracPartnerQ C T s +
       Real.exp (-T * diracEnergyS C s) * diracPartnerQ C S s) =
      primMarkedKernel C b S T := by
  have hint_pair : ∀ {p q : ℝ} (hp : 0 < p) (hq : 0 < q),
      IntegrableOn (fun s => Real.cos (b * s) * (Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s)) (Ioi 0) volume := fun {p q} hp hq => by
    have hQ_bd : ∀ s : ℝ, 0 ≤ diracPartnerQ C q s ∧ diracPartnerQ C q s ≤ (Real.pi / (4 * C)) * canonZ C q := fun s => by
      refine ⟨setIntegral_nonneg measurableSet_Ioi fun r hr => mul_nonneg (mul_nonneg (diracRhoS_nonneg hr.le) (diracBareKernelS_pos hC s r).le) (Real.exp_pos _).le, ?_⟩
      unfold diracPartnerQ canonZ; rw [← integral_const_mul]
      have hpt : ∀ r ∈ Ioi (0 : ℝ), diracRhoS r * diracBareKernelS C s r * Real.exp (-q * diracEnergyS C r) ≤
          (Real.pi / (4 * C)) * (diracRhoS r * Real.exp (-q * diracEnergyS C r)) := fun r hr =>
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernelS_le hC s r) (diracRhoS_nonneg hr.le)) (Real.exp_pos _).le).trans_eq (by ring)
      have hc_r : Continuous (fun r => diracRhoS r * diracBareKernelS C s r * Real.exp (-q * diracEnergyS C r)) :=
        (continuous_diracRhoS.mul ((continuous_diracBareKernelS hC).comp (continuous_const.prodMk continuous_id))).mul (by unfold diracEnergyS; fun_prop)
      exact setIntegral_mono_on (((integrableOn_diracRhoS_exp hC hq).const_mul (Real.pi / (4 * C))).mono' hc_r.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRhoS_nonneg hr.le) (diracBareKernelS_pos hC s r).le) (Real.exp_pos _).le)]; exact hpt r hr)))
        ((integrableOn_diracRhoS_exp hC hq).const_mul _) measurableSet_Ioi hpt
    have hc_prod : Continuous (fun w : ℝ × ℝ => diracRhoS w.2 * diracBareKernelS C w.1 w.2 * Real.exp (-q * diracEnergyS C w.2)) :=
      ((continuous_diracRhoS.comp continuous_snd).mul (continuous_diracBareKernelS hC)).mul (by unfold diracEnergyS; fun_prop)
    refine ((integrable_exp_neg_mul_sq (show 0 < p / (2 * C) by positivity)).integrableOn.const_mul ((Real.pi / (4 * C)) * canonZ C q)).mono'
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        ((by unfold diracEnergyS; fun_prop : Continuous _).aestronglyMeasurable.mul hc_prod.aestronglyMeasurable.integral_prod_right')) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hQ_bd s).1]
    calc |Real.cos (b * s)| * (Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s)
        ≤ Real.exp (-p * diracEnergyS C s) * diracPartnerQ C q s :=
          mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (hQ_bd s).1) (Real.abs_cos_le_one (b * s))
      _ ≤ Real.exp (-p * diracEnergyS C s) * ((Real.pi / (4 * C)) * canonZ C q) :=
          mul_le_mul_of_nonneg_left (hQ_bd s).2 (Real.exp_pos _).le
      _ = (Real.pi / (4 * C)) * canonZ C q * Real.exp (-(p / (2 * C)) * s ^ 2) := by
          unfold diracEnergyS; rw [show -(p / (2 * C)) * s ^ 2 = -p * (s ^ 2 / (2 * C)) by ring]; ring
  rw [show (fun s => Real.cos (b * s) * (Real.exp (-S * diracEnergyS C s) * diracPartnerQ C T s + Real.exp (-T * diracEnergyS C s) * diracPartnerQ C S s)) =
      fun s => Real.cos (b * s) * (Real.exp (-S * diracEnergyS C s) * diracPartnerQ C T s) + Real.cos (b * s) * (Real.exp (-T * diracEnergyS C s) * diracPartnerQ C S s) by ext s; ring,
    integral_add (hint_pair hS hT) (hint_pair hT hS), mul_add, markedCosTransform_one hC hS hT b, markedCosTransform_one hC hT hS b]
  unfold primMarkedKernel; rw [add_comm T S, mul_comm T S]; ring

end MarkedKernelIdentification

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
