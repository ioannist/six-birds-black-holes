/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Clipped Midpoint Inverse-Normal Scalar Source Law

This module constructs the finite-bit clipped midpoint inverse-normal scalar source
law used in the co-moving positive density-deformation source:
1. Standard normal density `stdNormalPDF` and cumulative distribution `stdNormalCDF`,
   together with strict monotonicity, symmetry `Φ(-x) = 1 - Φ(x)`, range `(0, 1)`,
   and exact inverse `stdNormalInv`.
2. Clipped normal quantile `clippedNormalQuantile M u = max (-M) (min M (Φ⁻¹(u)))`
   with deterministic bound `|ψ_M(u)| ≤ M`, symmetry `ψ_M(1 - u) = -ψ_M(u)`,
   global Lipschitz bound `√(2π) exp(M²/2)` on `(0, 1)`, and exact second-moment
   formula `∫₀¹ ψ_M(u)² du = (Φ(M) - Φ(-M)) - 2 M φ(M) + 2 M² (1 - Φ(M)) → 1`.
3. Finite-bit midpoint random variable `midpointNormalVar D j = ψ_{D^{1/8}}((j + 1/2)/2^D)`
   on `Fin (2^D)` with exact zero odd moments (`𝔼[ξ_D] = 0`, `𝔼[ξ_D^3] = 0`),
   deterministic bound `|ξ_D| ≤ D^{1/8}`, and variance limit `σ_D² → 1`.
4. Exact finite-mode product space `ModeDraw I D := I → Fin (2^D)` and two-factor
   independent product expectation `jointModeExpect`, proving exact centering of
   linear forms, diagonal expectation of quadratic forms, vanishing of all cubic
   forms, and exact product factorization across factors.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

/-- Standard real normal probability density `φ(x) = (√(2π))⁻¹ exp(-x²/2)`. -/
def stdNormalPDF (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

lemma stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x := by
  unfold stdNormalPDF; positivity

lemma stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  unfold stdNormalPDF; ring_nf

lemma continuous_stdNormalPDF : Continuous stdNormalPDF := by
  unfold stdNormalPDF; fun_prop

lemma integrable_stdNormalPDF : Integrable stdNormalPDF := by
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
  have heq : stdNormalPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
    ext x; unfold stdNormalPDF; ring_nf
  rw [heq]; exact h.const_mul _

lemma integral_stdNormalPDF : ∫ x : ℝ, stdNormalPDF x = 1 := by
  have heq : stdNormalPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
    ext x; unfold stdNormalPDF; ring_nf
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

lemma integral_Ioi_stdNormalPDF : ∫ x in Ioi (0 : ℝ), stdNormalPDF x = 1 / 2 := by
  have heq : stdNormalPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
    ext x; unfold stdNormalPDF; ring_nf
  rw [heq, integral_const_mul, integral_gaussian_Ioi (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi]
  have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hpos]

lemma stdNormalPDF_le_on_Icc {M x : ℝ} (_hM : 0 ≤ M) (hx : x ∈ Icc (-M) M) :
    stdNormalPDF M ≤ stdNormalPDF x := by
  unfold stdNormalPDF
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hxsq : x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  linarith

/-- Standard real normal cumulative distribution function `Φ(x) = 1/2 + ∫₀ˣ φ(t) dt`. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  1 / 2 + ∫ t in (0 : ℝ)..x, stdNormalPDF t

lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  simp [stdNormalCDF]

lemma hasDerivAt_stdNormalCDF (x : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (continuous_stdNormalPDF.intervalIntegrable 0 x)
    (continuous_stdNormalPDF.stronglyMeasurableAtFilter _ _)
    continuous_stdNormalPDF.continuousAt
  have h2 := (hasDerivAt_const x (1 / 2 : ℝ)).add h
  rw [zero_add] at h2
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma continuous_stdNormalCDF : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_stdNormalCDF x).continuousAt

lemma strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_stdNormalCDF x).deriv]; exact stdNormalPDF_pos x

lemma stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  unfold stdNormalCDF
  have h1 : ∫ t in (0 : ℝ)..(-x), stdNormalPDF t = -(∫ t in (0 : ℝ)..x, stdNormalPDF t) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) stdNormalPDF
    simp only [neg_zero] at hcomp
    have hsym : ∫ t in (-x)..(0 : ℝ), stdNormalPDF t = ∫ t in (0 : ℝ)..x, stdNormalPDF t := by
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun t _ => stdNormalPDF_neg t
    rw [intervalIntegral.integral_symm, hsym]
  linarith

lemma tendsto_stdNormalCDF_atTop : Tendsto stdNormalCDF atTop (𝓝 1) := by
  have hi : IntegrableOn stdNormalPDF (Ioi (0 : ℝ)) := integrable_stdNormalPDF.integrableOn
  have hlim := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hi tendsto_id
  have hadd := hlim.const_add (1 / 2 : ℝ)
  rw [integral_Ioi_stdNormalPDF] at hadd
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rwa [h1] at hadd

lemma tendsto_stdNormalCDF_atBot : Tendsto stdNormalCDF atBot (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => 1 - stdNormalCDF (-x)) atBot (𝓝 (1 - 1)) :=
    (tendsto_stdNormalCDF_atTop.comp tendsto_neg_atBot_atTop).const_sub 1
  have heq : (fun x : ℝ => 1 - stdNormalCDF (-x)) = stdNormalCDF := by
    ext x; rw [stdNormalCDF_neg]; ring
  rw [heq, sub_self] at hneg; exact hneg

lemma stdNormalCDF_mem_Ioo (x : ℝ) : stdNormalCDF x ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · by_contra hle
    push_neg at hle
    have hneg : stdNormalCDF (x - 1) < 0 := lt_of_lt_of_le (strictMono_stdNormalCDF (by linarith)) hle
    rcases eventually_atBot.mp
      (tendsto_stdNormalCDF_atBot.eventually (Ioi_mem_nhds (by linarith : stdNormalCDF (x - 1) / 2 < 0)))
      with ⟨B, hB⟩
    have hy1 := strictMono_stdNormalCDF.monotone (min_le_right B (x - 1))
    have hy2 := hB (min B (x - 1)) (min_le_left _ _)
    linarith
  · by_contra hge
    push_neg at hge
    have hgt : 1 < stdNormalCDF (x + 1) := lt_of_le_of_lt hge (strictMono_stdNormalCDF (by linarith))
    rcases eventually_atTop.mp
      (tendsto_stdNormalCDF_atTop.eventually (Iio_mem_nhds (by linarith : 1 < (1 + stdNormalCDF (x + 1)) / 2)))
      with ⟨B, hB⟩
    have hy1 := strictMono_stdNormalCDF.monotone (le_max_right B (x + 1))
    have hy2 := hB (max B (x + 1)) (le_max_left _ _)
    linarith

lemma stdNormalCDF_surj_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ∃ x : ℝ, stdNormalCDF x = u := by
  rcases eventually_atTop.mp (tendsto_stdNormalCDF_atTop.eventually (Ioi_mem_nhds hu.2)) with ⟨B, hB⟩
  rcases eventually_atBot.mp (tendsto_stdNormalCDF_atBot.eventually (Iio_mem_nhds hu.1)) with ⟨A, hA⟩
  rcases intermediate_value_Icc (le_trans (min_le_left A B) (le_max_left A B))
      continuous_stdNormalCDF.continuousOn
      ⟨le_of_lt (hA _ (min_le_left _ _)), le_of_lt (hB _ (le_max_right _ _))⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Exact inverse of `stdNormalCDF` on `(0, 1)` (extended by `0` outside `(0, 1)`). -/
def stdNormalInv (u : ℝ) : ℝ :=
  if hu : u ∈ Ioo (0 : ℝ) 1 then Classical.choose (stdNormalCDF_surj_Ioo hu) else 0

lemma stdNormalCDF_stdNormalInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    stdNormalCDF (stdNormalInv u) = u := by
  simp only [stdNormalInv, dif_pos hu]
  exact Classical.choose_spec (stdNormalCDF_surj_Ioo hu)

lemma stdNormalInv_stdNormalCDF (x : ℝ) : stdNormalInv (stdNormalCDF x) = x :=
  strictMono_stdNormalCDF.injective (stdNormalCDF_stdNormalInv (stdNormalCDF_mem_Ioo x))

lemma stdNormalInv_strictMonoOn : StrictMonoOn stdNormalInv (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  by_contra hle; push_neg at hle
  have hcdf := strictMono_stdNormalCDF.monotone hle
  rw [stdNormalCDF_stdNormalInv hu, stdNormalCDF_stdNormalInv hv] at hcdf
  linarith

lemma stdNormalInv_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    stdNormalInv (1 - u) = -stdNormalInv u := by
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  apply strictMono_stdNormalCDF.injective
  rw [stdNormalCDF_stdNormalInv h1u, stdNormalCDF_neg, stdNormalCDF_stdNormalInv hu]

/-- Clipped inverse normal quantile `ψ_M(u) = clip_{[-M, M]}(Φ⁻¹(u))`. -/
def clippedNormalQuantile (M u : ℝ) : ℝ :=
  max (-M) (min M (stdNormalInv u))

lemma clippedNormalQuantile_abs_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    |clippedNormalQuantile M u| ≤ M := by
  unfold clippedNormalQuantile
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clippedNormalQuantile_one_sub {M u : ℝ} (hM : 0 ≤ M) (hu : u ∈ Ioo (0 : ℝ) 1) :
    clippedNormalQuantile M (1 - u) = -clippedNormalQuantile M u := by
  unfold clippedNormalQuantile
  rw [stdNormalInv_one_sub hu]
  set z := stdNormalInv u
  rcases le_total z (-M) with h1 | h1
  · rw [min_eq_right (by linarith : z ≤ M), max_eq_left h1,
      min_eq_left (by linarith : M ≤ -z), max_eq_right (by linarith : -M ≤ M)]; ring
  · rcases le_total z M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1,
        min_eq_right (by linarith : -z ≤ M), max_eq_right (by linarith : -M ≤ -z)]
    · rw [min_eq_left h2, max_eq_right (by linarith : -M ≤ M),
        min_eq_right (by linarith : -z ≤ M), max_eq_left (by linarith : -z ≤ -M)]

lemma clippedNormalQuantile_monoOn (M : ℝ) : MonotoneOn (clippedNormalQuantile M) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  unfold clippedNormalQuantile
  have hi : stdNormalInv u ≤ stdNormalInv v := by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (stdNormalInv_strictMonoOn hu hv hlt)
  exact max_le_max_left _ (min_le_min_left _ hi)

lemma clippedNormalQuantile_lipschitz {M u v : ℝ} (hM : 0 ≤ M)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    |clippedNormalQuantile M u - clippedNormalQuantile M v| ≤
      Real.sqrt (2 * Real.pi) * Real.exp (M ^ 2 / 2) * |u - v| := by
  suffices hord : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a ≤ b →
      clippedNormalQuantile M b - clippedNormalQuantile M a ≤
        Real.sqrt (2 * Real.pi) * Real.exp (M ^ 2 / 2) * (b - a) by
    rcases le_total u v with h | h
    · have hm := clippedNormalQuantile_monoOn M hu hv h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact hord hu hv h
    · have hm := clippedNormalQuantile_monoOn M hv hu h
      rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hord hv hu h
  intro a b ha hb hab
  set x := clippedNormalQuantile M a
  set y := clippedNormalQuantile M b
  have hxy : x ≤ y := clippedNormalQuantile_monoOn M ha hb hab
  rcases eq_or_lt_of_le hxy with heq | hlt
  · rw [heq, sub_self]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (sub_nonneg.mpr hab)
  have hx_mem : x ∈ Icc (-M) M := abs_le.mp (clippedNormalQuantile_abs_le hM a)
  have hy_mem : y ∈ Icc (-M) M := abs_le.mp (clippedNormalQuantile_abs_le hM b)
  have ha_le : a ≤ stdNormalCDF x := by
    have hmin : min M (stdNormalInv a) < M := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt hy_mem.2)
    have hlt' : stdNormalInv a < M := by
      by_contra hge; push_neg at hge; rw [min_eq_left hge] at hmin; exact lt_irrefl _ hmin
    have hia : stdNormalInv a ≤ x := by
      change stdNormalInv a ≤ max (-M) (min M (stdNormalInv a))
      rw [min_eq_right hlt'.le]; exact le_max_right _ _
    simpa [stdNormalCDF_stdNormalInv ha] using strictMono_stdNormalCDF.monotone hia
  have hb_ge : stdNormalCDF y ≤ b := by
    have hym : -M < y := lt_of_le_of_lt hx_mem.1 hlt
    have hy_eq : y = min M (stdNormalInv b) := by
      change max (-M) (min M (stdNormalInv b)) = min M (stdNormalInv b)
      apply max_eq_right
      by_contra hlt'; push_neg at hlt'
      have : y = -M := max_eq_left hlt'.le
      linarith
    have hib : y ≤ stdNormalInv b := by rw [hy_eq]; exact min_le_right _ _
    simpa [stdNormalCDF_stdNormalInv hb] using strictMono_stdNormalCDF.monotone hib
  have hftc : stdNormalCDF y - stdNormalCDF x = ∫ t in x..y, stdNormalPDF t := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_stdNormalCDF t)
      (continuous_stdNormalPDF.intervalIntegrable x y)
  have hlow : (y - x) * stdNormalPDF M ≤ ∫ t in x..y, stdNormalPDF t := by
    rw [show (y - x) * stdNormalPDF M = ∫ _ in x..y, stdNormalPDF M by
      rw [intervalIntegral.integral_const, smul_eq_mul]]
    exact intervalIntegral.integral_mono_on hxy
      (continuous_const.intervalIntegrable x y)
      (continuous_stdNormalPDF.intervalIntegrable x y)
      (fun t ht => stdNormalPDF_le_on_Icc hM ⟨le_trans hx_mem.1 ht.1, le_trans ht.2 hy_mem.2⟩)
  have hprod : (y - x) * stdNormalPDF M ≤ b - a := by linarith
  have hinv_pdf : (stdNormalPDF M)⁻¹ = Real.sqrt (2 * Real.pi) * Real.exp (M ^ 2 / 2) := by
    unfold stdNormalPDF; rw [mul_inv, inv_inv, ← Real.exp_neg]; congr 1; ring_nf
  have hpos := stdNormalPDF_pos M
  calc y - x = ((y - x) * stdNormalPDF M) * (stdNormalPDF M)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
    _ ≤ (b - a) * (stdNormalPDF M)⁻¹ := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hpos.le)
    _ = Real.sqrt (2 * Real.pi) * Real.exp (M ^ 2 / 2) * (b - a) := by rw [hinv_pdf]; ring

lemma continuousOn_clippedNormalQuantile (M : ℝ) (hM : 0 ≤ M) :
    ContinuousOn (clippedNormalQuantile M) (Ioo (0 : ℝ) 1) := by
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set L := Real.sqrt (2 * Real.pi) * Real.exp (M ^ 2 / 2)
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun v hv hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |clippedNormalQuantile M v - clippedNormalQuantile M u|
      ≤ L * |v - u| := clippedNormalQuantile_lipschitz hM hv hu
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)

lemma clippedNormalQuantile_eq_on_Icc {M x : ℝ} (hx : x ∈ Icc (-M) M) :
    clippedNormalQuantile M (stdNormalCDF x) = x := by
  unfold clippedNormalQuantile
  rw [stdNormalInv_stdNormalCDF, min_eq_right hx.2, max_eq_right hx.1]

lemma clippedNormalQuantile_eq_neg_M {M u : ℝ} (hM : 0 ≤ M) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hle : u ≤ stdNormalCDF (-M)) :
    clippedNormalQuantile M u = -M := by
  unfold clippedNormalQuantile
  have hinv : stdNormalInv u ≤ -M := by
    by_contra hgt; push_neg at hgt
    have := strictMono_stdNormalCDF hgt
    rw [stdNormalCDF_stdNormalInv hu] at this; linarith
  rw [min_eq_right (by linarith), max_eq_left hinv]

lemma clippedNormalQuantile_eq_pos_M {M u : ℝ} (hM : 0 ≤ M) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hge : stdNormalCDF M ≤ u) :
    clippedNormalQuantile M u = M := by
  unfold clippedNormalQuantile
  have hinv : M ≤ stdNormalInv u := by
    by_contra hlt; push_neg at hlt
    have := strictMono_stdNormalCDF hlt
    rw [stdNormalCDF_stdNormalInv hu] at this; linarith
  rw [min_eq_left hinv, max_eq_right (by linarith)]

/-- Exact truncated second moment of the standard normal:
`∫_{-M}^{M} x² φ(x) dx = (Φ(M) - Φ(-M)) - 2 M φ(M)`. -/
theorem integral_sq_stdNormalPDF_Icc {M : ℝ} (_hM : 0 ≤ M) :
    ∫ x in (-M)..M, x ^ 2 * stdNormalPDF x =
      (stdNormalCDF M - stdNormalCDF (-M)) - 2 * M * stdNormalPDF M := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t => -t * stdNormalPDF t) ((x ^ 2 - 1) * stdNormalPDF x) x := by
    intro x
    have hpdf : HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
      unfold stdNormalPDF
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        convert (hp.neg.div_const 2) using 1; ring
      convert (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1; ring
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    convert hneg.mul hpdf using 1; ring
  have hint_sq : IntervalIntegrable (fun x => x ^ 2 * stdNormalPDF x) volume (-M) M :=
    (Continuous.intervalIntegrable (by have := continuous_stdNormalPDF; fun_prop) _ _)
  have hint_pdf : IntervalIntegrable stdNormalPDF volume (-M) M :=
    continuous_stdNormalPDF.intervalIntegrable _ _
  have hftc : ∫ x in (-M)..M, (x ^ 2 - 1) * stdNormalPDF x =
      (-M * stdNormalPDF M) - (-(-M) * stdNormalPDF (-M)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (Continuous.intervalIntegrable (by have := continuous_stdNormalPDF; fun_prop) _ _)
  have hsplit : ∫ x in (-M)..M, (x ^ 2 - 1) * stdNormalPDF x =
      (∫ x in (-M)..M, x ^ 2 * stdNormalPDF x) - (∫ x in (-M)..M, stdNormalPDF x) := by
    rw [← intervalIntegral.integral_sub hint_sq hint_pdf]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hcdf : ∫ x in (-M)..M, stdNormalPDF x = stdNormalCDF M - stdNormalCDF (-M) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_stdNormalCDF x) hint_pdf
  rw [stdNormalPDF_neg] at hftc
  linarith

/-- Elementary Gaussian tail bound `1 - Φ(M) ≤ φ(M) / M` for `M > 0`. -/
theorem one_sub_stdNormalCDF_le {M : ℝ} (hM : 0 < M) :
    1 - stdNormalCDF M ≤ stdNormalPDF M / M := by
  have hlim : Tendsto (fun R => stdNormalCDF R - stdNormalCDF M) atTop (𝓝 (1 - stdNormalCDF M)) :=
    tendsto_stdNormalCDF_atTop.sub_const _
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop M] with R hMR
  have hftc : stdNormalCDF R - stdNormalCDF M = ∫ t in M..R, stdNormalPDF t := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_stdNormalCDF t) (continuous_stdNormalPDF.intervalIntegrable M R)
  have hint_rhs : IntervalIntegrable (fun t => t / M * stdNormalPDF t) volume M R :=
    Continuous.intervalIntegrable (by have := continuous_stdNormalPDF; fun_prop) M R
  have hdom : ∫ t in M..R, stdNormalPDF t ≤ ∫ t in M..R, t / M * stdNormalPDF t := by
    apply intervalIntegral.integral_mono_on hMR (continuous_stdNormalPDF.intervalIntegrable M R) hint_rhs
    intro t ht
    have h1 : 1 ≤ t / M := (one_le_div hM).mpr ht.1
    nlinarith [stdNormalPDF_pos t]
  have hant : ∫ t in M..R, t / M * stdNormalPDF t =
      (-stdNormalPDF R / M) - (-stdNormalPDF M / M) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint_rhs
    intro x _
    unfold stdNormalPDF
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert (hp.neg.div_const 2) using 1; ring
    convert (((h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg).div_const M) using 1; ring
  have hposR : 0 ≤ stdNormalPDF R / M := div_nonneg (stdNormalPDF_pos R).le hM.le
  have hneg_simp : (-stdNormalPDF R / M) - (-stdNormalPDF M / M) =
      stdNormalPDF M / M - stdNormalPDF R / M := by ring
  linarith

/-- Exact closed-form integral of the squared clipped normal quantile on `(0, 1)`. -/
theorem integral_clippedNormalQuantile_sq {M : ℝ} (hM : 0 ≤ M) :
    ∫ u in (0 : ℝ)..1, (clippedNormalQuantile M u) ^ 2 =
      (stdNormalCDF M - stdNormalCDF (-M)) - 2 * M * stdNormalPDF M +
        2 * M ^ 2 * (1 - stdNormalCDF M) := by
  set a := stdNormalCDF (-M)
  set b := stdNormalCDF M
  have ha_mem : a ∈ Ioo (0 : ℝ) 1 := stdNormalCDF_mem_Ioo (-M)
  have hb_mem : b ∈ Ioo (0 : ℝ) 1 := stdNormalCDF_mem_Ioo M
  have hab : a ≤ b := strictMono_stdNormalCDF.monotone (by linarith)
  have h_ae_int : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun u => (clippedNormalQuantile M u) ^ 2) volume c d := by
    intro c d hc hcd hd
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
    have hcont : ContinuousOn (fun u => (clippedNormalQuantile M u) ^ 2) (Ioo c d) :=
      ((continuousOn_clippedNormalQuantile M hM).pow 2).mono
        (fun u hu => ⟨lt_of_le_of_lt hc hu.1, lt_of_lt_of_le hu.2 hd⟩)
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M ^ 2))
      (hcont.aestronglyMeasurable measurableSet_Ioo) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (clippedNormalQuantile_abs_le hM u) 2
  have hsplit1 : ∫ u in (0 : ℝ)..1, (clippedNormalQuantile M u) ^ 2 =
      ((∫ u in (0 : ℝ)..a, (clippedNormalQuantile M u) ^ 2) +
        (∫ u in a..b, (clippedNormalQuantile M u) ^ 2)) +
      (∫ u in b..1, (clippedNormalQuantile M u) ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (h_ae_int 0 a le_rfl ha_mem.1.le ha_mem.2.le)
        (h_ae_int a b ha_mem.1.le hab hb_mem.2.le),
      intervalIntegral.integral_add_adjacent_intervals
        (h_ae_int 0 b le_rfl hb_mem.1.le hb_mem.2.le)
        (h_ae_int b 1 hb_mem.1.le hb_mem.2.le le_rfl)]
  have hleft : ∫ u in (0 : ℝ)..a, (clippedNormalQuantile M u) ^ 2 = M ^ 2 * a := by
    have hcongr : ∫ u in (0 : ℝ)..a, (clippedNormalQuantile M u) ^ 2 = ∫ _ in (0 : ℝ)..a, M ^ 2 := by
      rw [intervalIntegral.integral_of_le ha_mem.1.le, intervalIntegral.integral_of_le ha_mem.1.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [clippedNormalQuantile_eq_neg_M hM ⟨hu.1, lt_trans hu.2 ha_mem.2⟩ hu.2.le]; ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hright : ∫ u in b..1, (clippedNormalQuantile M u) ^ 2 = M ^ 2 * (1 - b) := by
    have hcongr : ∫ u in b..1, (clippedNormalQuantile M u) ^ 2 = ∫ _ in b..1, M ^ 2 := by
      rw [intervalIntegral.integral_of_le hb_mem.2.le, intervalIntegral.integral_of_le hb_mem.2.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [clippedNormalQuantile_eq_pos_M hM ⟨lt_trans hb_mem.1 hu.1, hu.2⟩ hu.1.le]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hmid : ∫ u in a..b, (clippedNormalQuantile M u) ^ 2 = ∫ x in (-M)..M, x ^ 2 * stdNormalPDF x := by
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (a := -M) (b := M) (f := stdNormalCDF) (f' := stdNormalPDF)
      (g := fun u => (clippedNormalQuantile M u) ^ 2)
      (fun x _ => hasDerivAt_stdNormalCDF x)
      continuous_stdNormalPDF.continuousOn
      (((continuousOn_clippedNormalQuantile M hM).pow 2).mono fun u hu => by
        rcases hu with ⟨x, _, rfl⟩; exact stdNormalCDF_mem_Ioo x)
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc (-M) M := by rwa [Set.uIcc_of_le (by linarith)] at hx
    simp only [Function.comp_apply, clippedNormalQuantile_eq_on_Icc hx']
  rw [hsplit1, hleft, hmid, hright, integral_sq_stdNormalPDF_Icc hM]
  simp only [a, b, stdNormalCDF_neg M]
  ring

/-- Quantitative error bound for the continuous clipped normal variance `∫₀¹ ψ_M(u)² du` vs `1`. -/
theorem abs_integral_clippedNormalQuantile_sq_sub_one_le {M : ℝ} (hM : 1 ≤ M) :
    |(∫ u in (0 : ℝ)..1, (clippedNormalQuantile M u) ^ 2) - 1| ≤
      4 * M * stdNormalPDF M := by
  rw [integral_clippedNormalQuantile_sq (by linarith)]
  have hsym : stdNormalCDF (-M) = 1 - stdNormalCDF M := stdNormalCDF_neg M
  have htail_nonneg : 0 ≤ 1 - stdNormalCDF M := by linarith [(stdNormalCDF_mem_Ioo M).2]
  have htail_le : 1 - stdNormalCDF M ≤ stdNormalPDF M / M := one_sub_stdNormalCDF_le (by linarith)
  have hrew : (stdNormalCDF M - stdNormalCDF (-M)) - 2 * M * stdNormalPDF M +
      2 * M ^ 2 * (1 - stdNormalCDF M) - 1 =
      2 * (M ^ 2 - 1) * (1 - stdNormalCDF M) - 2 * M * stdNormalPDF M := by
    rw [hsym]; ring
  rw [hrew]
  have h1 : 0 ≤ 2 * (M ^ 2 - 1) * (1 - stdNormalCDF M) := by
    have : 0 ≤ M ^ 2 - 1 := by nlinarith
    positivity
  have h2 : 2 * (M ^ 2 - 1) * (1 - stdNormalCDF M) ≤ 2 * M * stdNormalPDF M := by
    have hMpos : 0 < M := by linarith
    have hstep : 2 * (M ^ 2 - 1) * (1 - stdNormalCDF M) ≤ 2 * M ^ 2 * (stdNormalPDF M / M) :=
      le_trans (by nlinarith) (mul_le_mul_of_nonneg_left htail_le (by positivity))
    have hsimp : 2 * M ^ 2 * (stdNormalPDF M / M) = 2 * M * stdNormalPDF M := by
      field_simp [ne_of_gt hMpos]
    linarith
  rw [abs_le]
  have hpdf := (stdNormalPDF_pos M).le
  constructor <;> nlinarith

/-! ### Finite-bit midpoint inverse-normal scalar law -/

/-- Midpoint grid coordinate `U_D(j) = (j + 1/2) / 2^D ∈ (0, 1)` for `j ∈ Fin (2^D)`. -/
def midpointGrid (D : ℕ) (j : Fin (2 ^ D)) : ℝ :=
  ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ D

lemma midpointGrid_mem_Ioo (D : ℕ) (j : Fin (2 ^ D)) :
    midpointGrid D j ∈ Ioo (0 : ℝ) 1 := by
  unfold midpointGrid
  have hden : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hj_lt : (j : ℝ) + 1 ≤ (2 : ℝ) ^ D := by exact_mod_cast j.isLt
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩

lemma midpointGrid_rev (D : ℕ) (j : Fin (2 ^ D)) :
    midpointGrid D (Fin.rev j) = 1 - midpointGrid D j := by
  unfold midpointGrid
  have hden : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hrev : ((Fin.rev j : ℕ) : ℝ) = (2 : ℝ) ^ D - 1 - (j : ℝ) := by
    have h1 : (Fin.rev j : ℕ) + (j : ℕ) + 1 = 2 ^ D := by rw [Fin.val_rev]; omega
    have h2 : ((Fin.rev j : ℕ) : ℝ) + (j : ℝ) + 1 = (2 : ℝ) ^ D := by exact_mod_cast h1
    linarith
  rw [hrev]; field_simp [hden]; ring

/-- Deterministic clip threshold `M_D = D^{1/8}`. -/
def clipThreshold (D : ℕ) : ℝ :=
  (D : ℝ) ^ ((1 : ℝ) / 8)

lemma clipThreshold_nonneg (D : ℕ) : 0 ≤ clipThreshold D :=
  Real.rpow_nonneg (Nat.cast_nonneg D) _

lemma one_le_clipThreshold {D : ℕ} (hD : 1 ≤ D) : 1 ≤ clipThreshold D :=
  Real.one_le_rpow (by exact_mod_cast hD) (by norm_num)

/-- Finite-bit midpoint inverse-normal scalar random variable
`ξ_D(j) = clip_{[-D^{1/8}, D^{1/8}]}(Φ⁻¹((j + 1/2)/2^D))`. -/
def midpointNormalVar (D : ℕ) (j : Fin (2 ^ D)) : ℝ :=
  clippedNormalQuantile (clipThreshold D) (midpointGrid D j)

lemma midpointNormalVar_abs_le (D : ℕ) (j : Fin (2 ^ D)) :
    |midpointNormalVar D j| ≤ clipThreshold D :=
  clippedNormalQuantile_abs_le (clipThreshold_nonneg D) _

lemma midpointNormalVar_rev (D : ℕ) (j : Fin (2 ^ D)) :
    midpointNormalVar D (Fin.rev j) = -midpointNormalVar D j := by
  unfold midpointNormalVar
  rw [midpointGrid_rev, clippedNormalQuantile_one_sub (clipThreshold_nonneg D) (midpointGrid_mem_Ioo D j)]

/-- Exact uniform expectation over the `D`-bit midpoint grid `Fin (2^D)`. -/
def midpointExpect (D : ℕ) (f : Fin (2 ^ D) → ℝ) : ℝ :=
  ((2 : ℝ) ^ D)⁻¹ * ∑ j : Fin (2 ^ D), f j

lemma midpointExpect_const (D : ℕ) (c : ℝ) : midpointExpect D (fun _ => c) = c := by
  unfold midpointExpect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hden : (2 : ℝ) ^ D ≠ 0 := by positivity
  field_simp [hden]

/-- Exact vanishing of all odd moments of `midpointNormalVar D` by midpoint symmetry. -/
theorem midpointExpect_odd_pow_eq_zero (D k : ℕ) :
    midpointExpect D (fun j => (midpointNormalVar D j) ^ (2 * k + 1)) = 0 := by
  unfold midpointExpect
  have hsum : ∑ j : Fin (2 ^ D), (midpointNormalVar D j) ^ (2 * k + 1) =
      -(∑ j : Fin (2 ^ D), (midpointNormalVar D j) ^ (2 * k + 1)) := by
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, midpointNormalVar_rev, Odd.neg_pow ⟨k, rfl⟩]
  have h0 : ∑ j : Fin (2 ^ D), (midpointNormalVar D j) ^ (2 * k + 1) = 0 := by linarith
  rw [h0, mul_zero]

/-- Exact zero mean `𝔼[ξ_D] = 0` for every `D`. -/
theorem midpointExpect_mean_zero (D : ℕ) :
    midpointExpect D (midpointNormalVar D) = 0 := by
  simpa using midpointExpect_odd_pow_eq_zero D 0

/-- Exact variance `σ_D² = 𝔼[ξ_D²]` of the clipped midpoint inverse-normal variable. -/
def midpointVariance (D : ℕ) : ℝ :=
  midpointExpect D (fun j => (midpointNormalVar D j) ^ 2)

lemma midpointVariance_nonneg (D : ℕ) : 0 ≤ midpointVariance D :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact midpoint-discretization error bound comparing `σ_D²` to `∫₀¹ ψ_{M_D}(u)² du`. -/
theorem abs_midpointVariance_sub_integral_le (D : ℕ) :
    |midpointVariance D - ∫ u in (0 : ℝ)..1, (clippedNormalQuantile (clipThreshold D) u) ^ 2| ≤
      clipThreshold D * Real.sqrt (2 * Real.pi) *
        Real.exp ((clipThreshold D) ^ 2 / 2) * (2 : ℝ) ^ (-(D : ℤ)) := by
  set M := clipThreshold D
  have hM : 0 ≤ M := clipThreshold_nonneg D
  set N : ℕ := 2 ^ D
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcell_int : ∀ k : ℕ, k < N →
      IntervalIntegrable (fun u => (clippedNormalQuantile M u) ^ 2) volume
        ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) := by
    intro k hk
    have ha : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    have hab : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNpos.le
    have hb : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have hcont : ContinuousOn (fun u => (clippedNormalQuantile M u) ^ 2)
        (Ioo ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :=
      ((continuousOn_clippedNormalQuantile M hM).pow 2).mono fun u hu =>
        ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M ^ 2))
      (hcont.aestronglyMeasurable measurableSet_Ioo) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (clippedNormalQuantile_abs_le hM u) 2
  have hsum_int : ∫ u in (0 : ℝ)..1, (clippedNormalQuantile M u) ^ 2 =
      ∑ j : Fin N, ∫ u in ((j : ℝ) / N)..(((j : ℕ) + 1 : ℕ) / (N : ℝ)),
        (clippedNormalQuantile M u) ^ 2 := by
    have h0 : ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
    have h1 : ((N : ℕ) : ℝ) / (N : ℝ) = 1 := div_self (ne_of_gt hNpos)
    have hparts := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun u => (clippedNormalQuantile M u) ^ 2)
      (a := fun k : ℕ => (k : ℝ) / (N : ℝ)) (n := N) (fun k hk => hcell_int k hk)
    dsimp only at hparts
    rw [h0, h1] at hparts
    rw [← hparts, ← Fin.sum_univ_eq_sum_range]
  have hvar_sum : midpointVariance D =
      ∑ j : Fin N, ∫ _ in ((j : ℝ) / N)..(((j : ℕ) + 1 : ℕ) / (N : ℝ)),
        (midpointNormalVar D j) ^ 2 := by
    unfold midpointVariance midpointExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = ((2 : ℝ) ^ D)⁻¹ := by
      have hNcast : (N : ℝ) = (2 : ℝ) ^ D := by simp [N]
      rw [hNcast, Nat.cast_add, Nat.cast_one]
      have hden : (2 : ℝ) ^ D ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hlen]
  rw [hvar_sum, hsum_int, ← Finset.sum_sub_distrib]
  set E := M * Real.sqrt (2 * Real.pi) * Real.exp (M ^ 2 / 2) * (2 : ℝ) ^ (-(D : ℤ))
  calc |∑ j : Fin N, ((∫ _ in ((j : ℝ) / N)..(((j : ℕ) + 1 : ℕ) / (N : ℝ)),
          (midpointNormalVar D j) ^ 2) -
          (∫ u in ((j : ℝ) / N)..(((j : ℕ) + 1 : ℕ) / (N : ℝ)),
            (clippedNormalQuantile M u) ^ 2))|
      ≤ ∑ j : Fin N, |(∫ _ in ((j : ℝ) / N)..(((j : ℕ) + 1 : ℕ) / (N : ℝ)),
          (midpointNormalVar D j) ^ 2) -
          (∫ u in ((j : ℝ) / N)..(((j : ℕ) + 1 : ℕ) / (N : ℝ)),
            (clippedNormalQuantile M u) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, ((N : ℝ)⁻¹ * E) := by
        refine Finset.sum_le_sum fun j _ => ?_
        set lo := (j : ℝ) / (N : ℝ)
        set hi := (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)
        have hlohi : lo ≤ hi := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (j : ℕ)) hNpos.le
        rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable lo hi) (hcell_int j j.isLt),
          intervalIntegral.integral_of_le hlohi, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hbd : ∀ u ∈ Ioo lo hi,
            |(midpointNormalVar D j) ^ 2 - (clippedNormalQuantile M u) ^ 2| ≤ E := by
          intro u hu
          have hu_ioo : u ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt (by positivity) hu.1,
              lt_of_lt_of_le hu.2 ((div_le_one hNpos).mpr (by exact_mod_cast j.isLt))⟩
          have hdist : |midpointGrid D j - u| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(D : ℤ)) := by
            have hNcast : (N : ℝ) = (2 : ℝ) ^ D := by simp [N]
            have hden : (2 : ℝ) ^ D ≠ 0 := by positivity
            have hmid : midpointGrid D j = (lo + hi) / 2 := by
              unfold midpointGrid; simp only [lo, hi, hNcast, Nat.cast_add, Nat.cast_one]
              field_simp [hden]; ring
            have hhalf : (hi - lo) / 2 = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(D : ℤ)) := by
              simp only [lo, hi, hNcast, Nat.cast_add, Nat.cast_one, zpow_neg, zpow_natCast]
              field_simp [hden]; ring
            rw [hmid, ← hhalf, abs_le]; constructor <;> linarith [hu.1, hu.2]
          have hlip := clippedNormalQuantile_lipschitz hM (midpointGrid_mem_Ioo D j) hu_ioo
          have hsum_abs : |midpointNormalVar D j + clippedNormalQuantile M u| ≤ 2 * M :=
            le_trans (abs_add_le _ _) (by linarith [midpointNormalVar_abs_le D j, clippedNormalQuantile_abs_le hM u])
          rw [show |(midpointNormalVar D j) ^ 2 - (clippedNormalQuantile M u) ^ 2| =
              |midpointNormalVar D j + clippedNormalQuantile M u| *
                |midpointNormalVar D j - clippedNormalQuantile M u| by rw [← abs_mul]; congr 1; ring]
          calc |midpointNormalVar D j + clippedNormalQuantile M u| *
                |midpointNormalVar D j - clippedNormalQuantile M u|
              ≤ (2 * M) * (Real.sqrt (2 * Real.pi) * Real.exp (M ^ 2 / 2) *
                  ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(D : ℤ)))) :=
                mul_le_mul hsum_abs (le_trans hlip (mul_le_mul_of_nonneg_left hdist (by positivity)))
                  (abs_nonneg _) (by linarith)
            _ = E := by ring
        calc |∫ u in Ioo lo hi, ((midpointNormalVar D j) ^ 2 - (clippedNormalQuantile M u) ^ 2)|
            = ‖∫ u in Ioo lo hi, ((midpointNormalVar D j) ^ 2 - (clippedNormalQuantile M u) ^ 2)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ E * (volume (Ioo lo hi)).toReal := by
              exact norm_setIntegral_le_of_norm_le_const
                measure_Ioo_lt_top (fun u hu => by rw [Real.norm_eq_abs]; exact hbd u hu)
          _ = (N : ℝ)⁻¹ * E := by
              rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hlohi)]
              have hlen : hi - lo = (N : ℝ)⁻¹ := by
                simp only [lo, hi, Nat.cast_add, Nat.cast_one]
                field_simp [ne_of_gt hNpos]; ring
              rw [hlen]; ring
    _ = E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hNpos]

/-- Variance limit `σ_D² → 1` as `D → ∞` for the literal clipped midpoint inverse-normal law. -/
theorem midpointVariance_tendsto_one : Tendsto midpointVariance atTop (𝓝 1) := by
  have hM_top : Tendsto clipThreshold atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have h_cont_err : Tendsto (fun D : ℕ => 4 * clipThreshold D * stdNormalPDF (clipThreshold D))
      atTop (𝓝 0) := by
    have hpoly : Tendsto (fun x : ℝ => 4 * x * stdNormalPDF x) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
        have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
        refine squeeze_zero_norm' (a := fun x => 2 * ((x ^ 2 / 2) ^ 1 * Real.exp (-(x ^ 2 / 2)))) ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one,
            show Real.exp (-x ^ 2 / 2) = Real.exp (-(x ^ 2 / 2)) by congr 1; ring]
          have : x ≤ x ^ 2 := by nlinarith
          nlinarith [Real.exp_pos (-(x ^ 2 / 2))]
        · simpa using h2.const_mul 2
      have heq : (fun x : ℝ => 4 * x * stdNormalPDF x) =
          fun x => (4 * (Real.sqrt (2 * Real.pi))⁻¹) * (x * Real.exp (-x ^ 2 / 2)) := by
        ext x; unfold stdNormalPDF; ring
      rw [heq]; simpa using hsub.const_mul (4 * (Real.sqrt (2 * Real.pi))⁻¹)
    exact hpoly.comp hM_top
  have h_disc_err : Tendsto (fun D : ℕ =>
      clipThreshold D * Real.sqrt (2 * Real.pi) *
        Real.exp ((clipThreshold D) ^ 2 / 2) * (2 : ℝ) ^ (-(D : ℤ))) atTop (𝓝 0) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rwa [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hbound : ∀ᶠ D : ℕ in atTop,
        clipThreshold D * Real.sqrt (2 * Real.pi) *
          Real.exp ((clipThreshold D) ^ 2 / 2) * (2 : ℝ) ^ (-(D : ℤ)) ≤
          Real.sqrt (2 * Real.pi) * ((D : ℝ) * Real.exp (-(1 / 4 : ℝ) * (D : ℝ))) := by
      filter_upwards [eventually_ge_atTop 16] with D hD
      have hDr : (16 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
      have hM_le_D : clipThreshold D ≤ (D : ℝ) := by
        unfold clipThreshold
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (Real.rpow_one _).le
      have hMsq_le : (clipThreshold D) ^ 2 / 2 ≤ (1 / 4 : ℝ) * (D : ℝ) := by
        have hsq : (clipThreshold D) ^ 2 = (D : ℝ) ^ ((1 : ℝ) / 4) := by
          unfold clipThreshold; rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
        rw [hsq]
        have ha : 0 ≤ (D : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hDpos.le _
        have hpow4 : ((D : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (D : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
        have h2le : (2 : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 4) := by
          by_contra hlt; push_neg at hlt
          have : ((D : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < 2 ^ 4 := pow_lt_pow_left₀ hlt ha (by norm_num)
          rw [hpow4] at this; norm_num at this; linarith
        have h2sq : (4 : ℝ) ≤ ((D : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
        have h2cu : (8 : ℝ) ≤ ((D : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 := by nlinarith
        have h4 : (8 : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 4) ≤ ((D : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by nlinarith
        rw [hpow4] at h4; linarith
      have h2pow : (2 : ℝ) ^ (-(D : ℤ)) = Real.exp (-(D : ℝ) * Real.log 2) := by
        rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, mul_comm (D : ℝ) (Real.log 2),
          Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [h2pow]
      have hexp_mul : Real.exp ((clipThreshold D) ^ 2 / 2) * Real.exp (-(D : ℝ) * Real.log 2) ≤
          Real.exp (-(1 / 4 : ℝ) * (D : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc clipThreshold D * Real.sqrt (2 * Real.pi) *
            Real.exp ((clipThreshold D) ^ 2 / 2) * Real.exp (-(D : ℝ) * Real.log 2)
          = Real.sqrt (2 * Real.pi) *
              (clipThreshold D * (Real.exp ((clipThreshold D) ^ 2 / 2) *
                Real.exp (-(D : ℝ) * Real.log 2))) := by ring
        _ ≤ Real.sqrt (2 * Real.pi) * ((D : ℝ) * Real.exp (-(1 / 4 : ℝ) * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hM_le_D hexp_mul (by positivity) hDpos.le) (by positivity)
    have hlim_rhs : Tendsto (fun D : ℕ =>
        Real.sqrt (2 * Real.pi) * ((D : ℝ) * Real.exp (-(1 / 4 : ℝ) * (D : ℝ)))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
      have heq : (fun D : ℕ => Real.sqrt (2 * Real.pi) * ((D : ℝ) * Real.exp (-(1 / 4 : ℝ) * (D : ℝ)))) =
          fun D : ℕ => (4 * Real.sqrt (2 * Real.pi)) * (((1 / 4 : ℝ) * (D : ℝ)) ^ 1 *
            Real.exp (-((1 / 4 : ℝ) * (D : ℝ)))) := by
        ext D; rw [pow_one]; ring_nf
      rw [heq]; simpa using h1.const_mul (4 * Real.sqrt (2 * Real.pi))
    refine squeeze_zero' (Eventually.of_forall fun D => ?_) hbound hlim_rhs
    exact mul_nonneg (mul_nonneg (mul_nonneg (clipThreshold_nonneg D) (Real.sqrt_nonneg _))
      (Real.exp_pos _).le) (zpow_nonneg (by norm_num) _)
  have hsum_zero : Tendsto (fun D : ℕ =>
      clipThreshold D * Real.sqrt (2 * Real.pi) *
        Real.exp ((clipThreshold D) ^ 2 / 2) * (2 : ℝ) ^ (-(D : ℤ)) +
      4 * clipThreshold D * stdNormalPDF (clipThreshold D)) atTop (𝓝 0) := by
    simpa using h_disc_err.add h_cont_err
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hsum_zero) ε hε with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1, fun D hD => ?_⟩
  rw [Real.dist_eq]
  have h1 : 1 ≤ D := le_trans (le_max_right _ _) hD
  have htri : |midpointVariance D - 1| ≤
      |midpointVariance D - ∫ u in (0 : ℝ)..1, (clippedNormalQuantile (clipThreshold D) u) ^ 2| +
      |(∫ u in (0 : ℝ)..1, (clippedNormalQuantile (clipThreshold D) u) ^ 2) - 1| := by
    have := abs_add_le
      (midpointVariance D - ∫ u in (0 : ℝ)..1, (clippedNormalQuantile (clipThreshold D) u) ^ 2)
      ((∫ u in (0 : ℝ)..1, (clippedNormalQuantile (clipThreshold D) u) ^ 2) - 1)
    simpa [sub_add_sub_cancel] using this
  have hsmall := hN₁ D (le_trans (le_max_left _ _) hD)
  have hnn : 0 ≤ clipThreshold D * Real.sqrt (2 * Real.pi) *
      Real.exp ((clipThreshold D) ^ 2 / 2) * (2 : ℝ) ^ (-(D : ℤ)) +
      4 * clipThreshold D * stdNormalPDF (clipThreshold D) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (clipThreshold_nonneg D) (Real.sqrt_nonneg _))
      (Real.exp_pos _).le) (zpow_nonneg (by norm_num) _))
      (mul_nonneg (mul_nonneg (by norm_num) (clipThreshold_nonneg D)) (stdNormalPDF_pos _).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hsmall
  linarith [abs_midpointVariance_sub_integral_le D,
    abs_integral_clippedNormalQuantile_sq_sub_one_le (one_le_clipThreshold h1)]

/-! ### Finite-mode independent product space and exact expectations -/

/-- Independent finite-head sample draw `ω : I → Fin (2^D)` over a finite mode set `I`. -/
abbrev ModeDraw (I : Finset ℕ) (D : ℕ) := (n : I) → Fin (2 ^ D)

/-- Exact uniform expectation on `ModeDraw I D` for complex-valued observables. -/
def modeExpect (I : Finset ℕ) (D : ℕ) (F : ModeDraw I D → ℂ) : ℂ :=
  ((Fintype.card (ModeDraw I D) : ℝ) : ℂ)⁻¹ * ∑ ω : ModeDraw I D, F ω

/-- Exact uniform expectation on `ModeDraw I D` for real-valued observables. -/
def modeExpectR (I : Finset ℕ) (D : ℕ) (F : ModeDraw I D → ℝ) : ℝ :=
  (Fintype.card (ModeDraw I D) : ℝ)⁻¹ * ∑ ω : ModeDraw I D, F ω

lemma card_modeDraw_pos (I : Finset ℕ) (D : ℕ) : (0 : ℝ) < (Fintype.card (ModeDraw I D) : ℝ) := by
  have : 0 < Fintype.card (ModeDraw I D) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by positivity⟩⟩
  exact_mod_cast this

lemma modeExpect_ofReal (I : Finset ℕ) (D : ℕ) (F : ModeDraw I D → ℝ) :
    modeExpect I D (fun ω => (F ω : ℂ)) = (modeExpectR I D F : ℂ) := by
  unfold modeExpect modeExpectR; simp [Complex.ofReal_mul, Complex.ofReal_sum]

lemma modeExpect_const (I : Finset ℕ) (D : ℕ) (c : ℂ) :
    modeExpect I D (fun _ => c) = c := by
  unfold modeExpect
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : ((Fintype.card (ModeDraw I D) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (card_modeDraw_pos I D)
  have hcast : (Fintype.card (ModeDraw I D) : ℂ) = ((Fintype.card (ModeDraw I D) : ℝ) : ℂ) := by simp
  rw [hcast]; field_simp [hne]

lemma modeExpect_add (I : Finset ℕ) (D : ℕ) (F G : ModeDraw I D → ℂ) :
    modeExpect I D (fun ω => F ω + G ω) = modeExpect I D F + modeExpect I D G := by
  unfold modeExpect; rw [Finset.sum_add_distrib, mul_add]

lemma modeExpect_sub (I : Finset ℕ) (D : ℕ) (F G : ModeDraw I D → ℂ) :
    modeExpect I D (fun ω => F ω - G ω) = modeExpect I D F - modeExpect I D G := by
  unfold modeExpect; rw [Finset.sum_sub_distrib, mul_sub]

lemma modeExpect_const_mul (I : Finset ℕ) (D : ℕ) (c : ℂ) (F : ModeDraw I D → ℂ) :
    modeExpect I D (fun ω => c * F ω) = c * modeExpect I D F := by
  unfold modeExpect; rw [← Finset.mul_sum]; ring

lemma modeExpect_sum {ι : Type*} (s : Finset ι) (I : Finset ℕ) (D : ℕ)
    (F : ι → ModeDraw I D → ℂ) :
    modeExpect I D (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, modeExpect I D (F i) := by
  unfold modeExpect; rw [Finset.sum_comm, Finset.mul_sum]

lemma norm_modeExpect_le (I : Finset ℕ) (D : ℕ) (F : ModeDraw I D → ℂ) {B : ℝ}
    (hB : ∀ ω : ModeDraw I D, ‖F ω‖ ≤ B) :
    ‖modeExpect I D F‖ ≤ B := by
  unfold modeExpect
  have hpos := card_modeDraw_pos I D
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc (Fintype.card (ModeDraw I D) : ℝ)⁻¹ * ‖∑ ω : ModeDraw I D, F ω‖
      ≤ (Fintype.card (ModeDraw I D) : ℝ)⁻¹ * ∑ ω : ModeDraw I D, ‖F ω‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card (ModeDraw I D) : ℝ)⁻¹ * ∑ _ω : ModeDraw I D, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => hB ω) (by positivity)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [ne_of_gt hpos]

/-- Exact coordinatewise factorization of a product observable across independent modes. -/
theorem modeExpect_prod (I : Finset ℕ) (D : ℕ) (f : (n : I) → Fin (2 ^ D) → ℝ) :
    modeExpectR I D (fun ω => ∏ n : I, f n (ω n)) =
      ∏ n : I, midpointExpect D (f n) := by
  unfold modeExpectR midpointExpect
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [← Fintype.prod_sum (fun (n : I) (j : Fin (2 ^ D)) => f n j)]
  congr 1
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin]
  simp [inv_pow]

/-- Exact factorization of a product over any subset `s ⊆ I` of independent modes. -/
theorem modeExpectR_finset_prod (I : Finset ℕ) (D : ℕ) (s : Finset I)
    (f : (n : I) → Fin (2 ^ D) → ℝ) :
    modeExpectR I D (fun ω => ∏ n ∈ s, f n (ω n)) =
      ∏ n ∈ s, midpointExpect D (f n) := by
  classical
  let g : (n : I) → Fin (2 ^ D) → ℝ := fun n j => if n ∈ s then f n j else 1
  have h1 : (fun ω : ModeDraw I D => ∏ n ∈ s, f n (ω n)) = fun ω => ∏ n : I, g n (ω n) := by
    ext ω
    symm
    rw [← Finset.prod_subset (Finset.subset_univ s) (fun n _ hn => if_neg hn)]
    exact Finset.prod_congr rfl fun n hn => if_pos hn
  rw [h1, modeExpect_prod I D g]
  rw [← Finset.prod_subset (Finset.subset_univ s) (fun n _ hn => by
    show midpointExpect D (fun j => if n ∈ s then f n j else 1) = 1
    simp only [if_neg hn]; exact midpointExpect_const D 1)]
  refine Finset.prod_congr rfl fun n hn => ?_
  show midpointExpect D (fun j => if n ∈ s then f n j else 1) = midpointExpect D (f n)
  simp only [if_pos hn]

/-- Single-mode marginal expectation identity on `ModeDraw I D`. -/
theorem modeExpectR_single (I : Finset ℕ) (D : ℕ) (n : I) (f : Fin (2 ^ D) → ℝ) :
    modeExpectR I D (fun ω => f (ω n)) = midpointExpect D f := by
  simpa using modeExpectR_finset_prod I D {n} (fun _ => f)

/-- Exact two-mode expectation: diagonal gives `σ_D²`, off-diagonal gives `0`. -/
theorem modeExpectR_pair (I : Finset ℕ) (D : ℕ) (n m : I) :
    modeExpectR I D (fun ω => midpointNormalVar D (ω n) * midpointNormalVar D (ω m)) =
      if n = m then midpointVariance D else 0 := by
  classical
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte, ← sq]
    exact modeExpectR_single I D n (fun j => (midpointNormalVar D j) ^ 2)
  · simp only [hnm, ↓reduceIte]
    have h := modeExpectR_finset_prod I D ({n, m} : Finset I) (fun _ => midpointNormalVar D)
    simp only [Finset.prod_pair hnm, midpointExpect_mean_zero, zero_mul] at h
    exact h

/-- Exact vanishing of every triple product `𝔼[ξ_{n,D} ξ_{m,D} ξ_{k,D}] = 0`. -/
theorem modeExpectR_triple (I : Finset ℕ) (D : ℕ) (n m k : I) :
    modeExpectR I D (fun ω =>
      midpointNormalVar D (ω n) * midpointNormalVar D (ω m) * midpointNormalVar D (ω k)) = 0 := by
  classical
  by_cases hnm : n = m
  · subst hnm
    by_cases hnk : n = k
    · subst hnk
      have hcube : (fun ω : ModeDraw I D =>
          midpointNormalVar D (ω n) * midpointNormalVar D (ω n) * midpointNormalVar D (ω n)) =
          fun ω => (midpointNormalVar D (ω n)) ^ (2 * 1 + 1) := by ext ω; ring
      rw [hcube, modeExpectR_single I D n (fun j => (midpointNormalVar D j) ^ (2 * 1 + 1))]
      exact midpointExpect_odd_pow_eq_zero D 1
    · have h := modeExpectR_finset_prod I D ({n, k} : Finset I)
        (fun r j => if r = n then (midpointNormalVar D j) ^ 2 else midpointNormalVar D j)
      simp only [Finset.prod_pair hnk, ↓reduceIte, if_neg (Ne.symm hnk), sq,
        midpointExpect_mean_zero, mul_zero] at h
      exact h
  · by_cases hnk : n = k
    · subst hnk
      have h := modeExpectR_finset_prod I D ({n, m} : Finset I)
        (fun r j => if r = n then (midpointNormalVar D j) ^ 2 else midpointNormalVar D j)
      simp only [Finset.prod_pair hnm, ↓reduceIte, if_neg (Ne.symm hnm),
        midpointExpect_mean_zero, mul_zero] at h
      convert h using 2; ext ω; ring
    · by_cases hmk : m = k
      · subst hmk
        have h := modeExpectR_finset_prod I D ({n, m} : Finset I)
          (fun r j => if r = n then midpointNormalVar D j else (midpointNormalVar D j) ^ 2)
        simp only [Finset.prod_pair hnm, ↓reduceIte, if_neg (Ne.symm hnm),
          midpointExpect_mean_zero, zero_mul] at h
        convert h using 2; ext ω; ring
      · have h := modeExpectR_finset_prod I D ({n, m, k} : Finset I) (fun _ => midpointNormalVar D)
        have hnot : n ∉ ({m, k} : Finset I) := by simp [hnm, hnk]
        simp only [Finset.prod_insert hnot, Finset.prod_pair hmk,
          midpointExpect_mean_zero, zero_mul] at h
        convert h using 2; ext ω; ring

/-- Complex expectation of a linear combination of independent midpoint normal modes is zero. -/
theorem modeExpect_linear_eq_zero (I : Finset ℕ) (D : ℕ) (c : I → ℂ) :
    modeExpect I D (fun ω => ∑ n : I, c n * (midpointNormalVar D (ω n) : ℂ)) = 0 := by
  rw [modeExpect_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [modeExpect_const_mul, modeExpect_ofReal, modeExpectR_single, midpointExpect_mean_zero]; simp

/-- Complex expectation of a bilinear form in independent midpoint normal modes equals
`σ_D² ∑_n Q_{nn}`. -/
theorem modeExpect_bilinear_eq (I : Finset ℕ) (D : ℕ) (Q : I → I → ℂ) :
    modeExpect I D (fun ω => ∑ n : I, ∑ m : I,
        Q n m * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω m) : ℂ)) =
      (midpointVariance D : ℂ) * ∑ n : I, Q n n := by
  rw [modeExpect_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [modeExpect_sum, Finset.sum_eq_single n]
  · have hmul : (fun ω : ModeDraw I D =>
        Q n n * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω n) : ℂ)) =
        fun ω => Q n n * ((midpointNormalVar D (ω n) * midpointNormalVar D (ω n) : ℝ) : ℂ) := by
      ext ω; push_cast; ring
    rw [hmul, modeExpect_const_mul, modeExpect_ofReal, modeExpectR_pair]; simp [mul_comm]
  · intro m _ hmn
    have hmul : (fun ω : ModeDraw I D =>
        Q n m * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω m) : ℂ)) =
        fun ω => Q n m * ((midpointNormalVar D (ω n) * midpointNormalVar D (ω m) : ℝ) : ℂ) := by
      ext ω; push_cast; ring
    rw [hmul, modeExpect_const_mul, modeExpect_ofReal, modeExpectR_pair, if_neg (Ne.symm hmn)]; simp
  · intro h; exact absurd (Finset.mem_univ n) h

/-- Exact vanishing of every complex trilinear form in independent midpoint normal modes. -/
theorem modeExpect_trilinear_eq_zero (I : Finset ℕ) (D : ℕ) (T : I → I → I → ℂ) :
    modeExpect I D (fun ω => ∑ n : I, ∑ m : I, ∑ k : I,
        T n m k * (midpointNormalVar D (ω n) : ℂ) *
          (midpointNormalVar D (ω m) : ℂ) * (midpointNormalVar D (ω k) : ℂ)) = 0 := by
  rw [modeExpect_sum]; refine Finset.sum_eq_zero fun n _ => ?_
  rw [modeExpect_sum]; refine Finset.sum_eq_zero fun m _ => ?_
  rw [modeExpect_sum]; refine Finset.sum_eq_zero fun k _ => ?_
  have hmul : (fun ω : ModeDraw I D =>
      T n m k * (midpointNormalVar D (ω n) : ℂ) *
        (midpointNormalVar D (ω m) : ℂ) * (midpointNormalVar D (ω k) : ℂ)) =
      fun ω => T n m k *
        ((midpointNormalVar D (ω n) * midpointNormalVar D (ω m) *
          midpointNormalVar D (ω k) : ℝ) : ℂ) := by
    ext ω; push_cast; ring
  rw [hmul, modeExpect_const_mul, modeExpect_ofReal, modeExpectR_triple]; simp

/-- Exact independent two-factor product expectation over `ModeDraw I₁ D₁ × ModeDraw I₂ D₂`. -/
def jointModeExpect (I₁ : Finset ℕ) (D₁ : ℕ) (I₂ : Finset ℕ) (D₂ : ℕ)
    (F : ModeDraw I₁ D₁ → ModeDraw I₂ D₂ → ℂ) : ℂ :=
  modeExpect I₁ D₁ (fun ω₁ => modeExpect I₂ D₂ (fun ω₂ => F ω₁ ω₂))

/-- Exact product factorization across the two independently drawn factor arrays. -/
theorem jointModeExpect_mul (I₁ : Finset ℕ) (D₁ : ℕ) (I₂ : Finset ℕ) (D₂ : ℕ)
    (F₁ : ModeDraw I₁ D₁ → ℂ) (F₂ : ModeDraw I₂ D₂ → ℂ) :
    jointModeExpect I₁ D₁ I₂ D₂ (fun ω₁ ω₂ => F₁ ω₁ * F₂ ω₂) =
      modeExpect I₁ D₁ F₁ * modeExpect I₂ D₂ F₂ := by
  unfold jointModeExpect
  simp_rw [modeExpect_const_mul]
  have hcomm : (fun ω₁ => F₁ ω₁ * modeExpect I₂ D₂ F₂) =
      fun ω₁ => modeExpect I₂ D₂ F₂ * F₁ ω₁ := by ext ω₁; ring
  rw [hcomm, modeExpect_const_mul, mul_comm]

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
