/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.ReplicaCoMovingCollision
import SixBirdsBH.Replica.Gravitational.ReplicaDiracReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Geometric Short-Arc Kernel, Full Reflecting NS Winding Error, Annular & Handle Residues

Establishes the geometric and common-annular short-arc collision asymptotics in both ordered
orientations `(B - T, T)` and `(T, B - T)` as `T ↓ 0`:
1. Smooth even Gaussian kernel `hFunc y = y / (2 sinh(y / 2))` (`hFunc 0 = 1`): global bounds
   `0 < hFunc y ≤ 1`, `0 ≤ 1 - hFunc y ≤ y²`, continuity, standard Gaussian moments, and
   `primMarkedKernel C L S T` (`M_prim = M_co_C`) with quantitative `O(T)` short-arc bound.
2. Full reflecting NS image sum `gVac x = 1 / (4π sinh(x / 2))`: uniform non-primitive tail
   bound `|G_prim - G_L| ≤ d₀(b₀) e^{-L / 2}` for `0 < b₀ ≤ L`, `0 < x < L`, yielding the
   uniform full-winding kernel error `|M_prim - M_geo| ≤ q_B T_C(B, L)` with
   `q_B = (d₀(b₀) / B) exp(B / (24 C))`.
3. Common marked/empty annular covariance residues for both `M_co = M_prim` and full `M_geo`:
   `T C_FZ^{co} → C_{Z_B, Z_β} / (2π)`, `T C_FZ^{grav} → C_{Z_B, Z_β} / (2π)`, and
   `T (C_FZ^{grav} - C_FZ^{co}) → 0` in both ordered orientations.
4. Full-domain handle short-arc residue via `H_X = D_X M_geo + E_X` priced by the `P₀ + P₁`
   Weil–Petersson envelope and preselected spin section: `T g_F^{grav} → g_Z(B) / (2π)` in both
   ordered orientations.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set
open SixBirdsBH.Replica.Gravitational.ReplicaDirac

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

/-! ### Section 1: Smooth Kernel `h(y) = y / (2 sinh(y/2))` & Primitive Kernel `M_prim` -/

/-- Smooth even kernel `h(y) = y / (2 sinh(y / 2))` with removable singularity `h(0) = 1`. -/
def hFunc (y : ℝ) : ℝ := if y = 0 then 1 else y / (2 * Real.sinh (y / 2))

private lemma one_le_cosh_geo (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, sq_nonneg (Real.exp x - 1),
    show Real.exp x * (Real.exp x + Real.exp (-x) - 2) = (Real.exp x - 1) ^ 2 by linear_combination hmul]

private lemma le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
      (fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => Real.sinh t - t) (Real.cosh x - 1) x :=
          (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
        rw [hd.deriv]; linarith [one_le_cosh_geo x])
  have h0 := hmono (Set.self_mem_Ici) hu hu
  simp only [Real.sinh_zero, sub_zero] at h0; linarith

lemma hFunc_even (y : ℝ) : hFunc (-y) = hFunc y := by
  unfold hFunc
  by_cases hy : y = 0
  · subst hy; simp
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    rw [if_neg hny, if_neg hy, show -y / 2 = -(y / 2) by ring, Real.sinh_neg]; ring

lemma hFunc_pos (y : ℝ) : 0 < hFunc y := by
  wlog hy : 0 ≤ y generalizing y
  · rw [← hFunc_even]; exact this (-y) (by linarith)
  unfold hFunc
  by_cases h0 : y = 0
  · rw [if_pos h0]; exact zero_lt_one
  · rw [if_neg h0]
    have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    have hsh : 0 < Real.sinh (y / 2) := lt_of_lt_of_le (half_pos hy') (le_sinh_of_nonneg (half_pos hy').le)
    positivity

lemma hFunc_le_one (y : ℝ) : hFunc y ≤ 1 := by
  wlog hy : 0 ≤ y generalizing y
  · rw [← hFunc_even]; exact this (-y) (by linarith)
  unfold hFunc
  by_cases h0 : y = 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    have hsh : y / 2 ≤ Real.sinh (y / 2) := le_sinh_of_nonneg (half_pos hy').le
    exact (div_le_one (by linarith)).mpr (by linarith)

/-- Global quadratic remainder bound `0 ≤ 1 - h(y) ≤ y²` for all `y : ℝ`. -/
theorem one_sub_hFunc_le_sq (y : ℝ) : 0 ≤ 1 - hFunc y ∧ 1 - hFunc y ≤ y ^ 2 := by
  refine ⟨by linarith [hFunc_le_one y], ?_⟩
  wlog hy : 0 ≤ y generalizing y
  · rw [← hFunc_even, ← neg_sq]; exact this (-y) (by linarith)
  by_cases h0 : y = 0
  · subst h0; simp [hFunc]
  have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
  by_cases h1 : 1 ≤ y
  · have hpos := hFunc_pos y; nlinarith
  push_neg at h1
  set u : ℝ := y / 2
  have hu0 : 0 < u := half_pos hy'
  have hu1 : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have hcosh_bd : ∀ x ∈ Icc (0 : ℝ) (1 / 2), Real.cosh x ≤ 3 := fun x hx => by
    rw [Real.cosh_eq]
    have he1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hx.2])
    have he2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    linarith [Real.exp_one_lt_d9]
  have hf2_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ 24 * x - Real.sinh x := by
    have hm : MonotoneOn (fun t : ℝ => 24 * t - Real.sinh t) (Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (by fun_prop) (by fun_prop)
        (fun x hx => by
          have hd : HasDerivAt (fun t : ℝ => 24 * t - Real.sinh t) (24 - Real.cosh x) x := by
            simpa using ((hasDerivAt_id x).const_mul 24).sub (Real.hasDerivAt_sinh x)
          rw [hd.deriv]; linarith [hcosh_bd x (interior_subset hx)])
    intro x hx; have := hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
    simpa using this
  have hf1_nn : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ 12 * x ^ 2 + 1 - Real.cosh x := by
    have hm : MonotoneOn (fun t : ℝ => 12 * t ^ 2 + 1 - Real.cosh t) (Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (by fun_prop) (by fun_prop)
        (fun x hx => by
          have hd : HasDerivAt (fun t : ℝ => 12 * t ^ 2 + 1 - Real.cosh t) (24 * x - Real.sinh x) x := by
            have hp : HasDerivAt (fun t : ℝ => 12 * t ^ 2 + 1) (24 * x) x := by
              convert (((hasDerivAt_pow 2 x).const_mul 12).add_const 1) using 1; ring
            exact hp.sub (Real.hasDerivAt_cosh x)
          rw [hd.deriv]; exact hf2_nn x (interior_subset hx))
    intro x hx; have := hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
    simpa using this
  have hf0_nn : 0 ≤ 4 * u ^ 3 + u - Real.sinh u := by
    have hm : MonotoneOn (fun t : ℝ => 4 * t ^ 3 + t - Real.sinh t) (Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (by fun_prop) (by fun_prop)
        (fun x hx => by
          have hd : HasDerivAt (fun t : ℝ => 4 * t ^ 3 + t - Real.sinh t) (12 * x ^ 2 + 1 - Real.cosh x) x := by
            have hp : HasDerivAt (fun t : ℝ => 4 * t ^ 3 + t) (12 * x ^ 2 + 1) x := by
              convert (((hasDerivAt_pow 3 x).const_mul 4).add (hasDerivAt_id x)) using 1; ring
            exact hp.sub (Real.hasDerivAt_sinh x)
          rw [hd.deriv]; exact hf1_nn x (interior_subset hx))
    have := hm (left_mem_Icc.mpr (by norm_num)) ⟨hu0.le, hu1⟩ hu0.le
    simpa using this
  have hsh_ge : u ≤ Real.sinh u := le_sinh_of_nonneg hu0.le
  have hsh_pos : 0 < Real.sinh u := lt_of_lt_of_le hu0 hsh_ge
  unfold hFunc; rw [if_neg h0]
  rw [show 1 - y / (2 * Real.sinh (y / 2)) = (Real.sinh u - u) / Real.sinh u by
    dsimp only [u]; field_simp [hsh_pos.ne']]
  calc (Real.sinh u - u) / Real.sinh u ≤ (4 * u ^ 3) / Real.sinh u := div_le_div_of_nonneg_right (by linarith) hsh_pos.le
    _ ≤ (4 * u ^ 3) / u := div_le_div_of_nonneg_left (by positivity) hu0 hsh_ge
    _ = y ^ 2 := by dsimp only [u]; field_simp [hy'.ne']; norm_num

lemma continuous_hFunc : Continuous hFunc := by
  rw [continuous_iff_continuousAt]; intro y
  by_cases hy : y = 0
  · subst hy
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨min (Real.sqrt ε) 1, lt_min (Real.sqrt_pos.mpr hε) zero_lt_one, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    have h1 := one_sub_hFunc_le_sq x
    have hlt : x ^ 2 < ε := by
      have habs : |x| < Real.sqrt ε := lt_of_lt_of_le hx (min_le_left _ _)
      have hsq : |x| ^ 2 < (Real.sqrt ε) ^ 2 := by nlinarith [abs_nonneg x, Real.sqrt_nonneg ε]
      rwa [sq_abs, Real.sq_sqrt hε.le] at hsq
    rw [Real.dist_eq, show hFunc 0 = 1 by simp [hFunc], abs_sub_comm, abs_of_nonneg h1.1]
    exact lt_of_le_of_lt h1.2 hlt
  · have hsh_ne : 2 * Real.sinh (y / 2) ≠ 0 := by
      have hne : Real.sinh (y / 2) ≠ 0 := by
        rcases lt_or_gt_of_ne hy with hlt | hgt
        · have : Real.sinh (-(y / 2)) ≥ -(y / 2) := le_sinh_of_nonneg (by linarith)
          rw [Real.sinh_neg] at this; linarith
        · have : Real.sinh (y / 2) ≥ y / 2 := le_sinh_of_nonneg (by linarith)
          linarith
      exact mul_ne_zero two_ne_zero hne
    have hc : ContinuousAt (fun t : ℝ => t / (2 * Real.sinh (t / 2))) y :=
      continuousAt_id.div (continuousAt_const.mul (Real.continuous_sinh.continuousAt.comp (continuousAt_id.div_const 2))) hsh_ne
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with t ht
    unfold hFunc; rw [if_neg ht]

lemma stdNormalPDF_first_moment :
    Integrable (fun z : ℝ => z * stdNormalPDF z) volume ∧ ∫ z : ℝ, z * stdNormalPDF z = 0 := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hint0 : Integrable (fun z : ℝ => z * Real.exp (-(1 / 2) * z ^ 2)) volume := by
    simpa [Real.rpow_one] using integrable_rpow_mul_exp_neg_mul_sq h12 (by norm_num : (-1 : ℝ) < 1)
  have hint : Integrable (fun z : ℝ => z * stdNormalPDF z) volume := by
    have : (fun z : ℝ => z * stdNormalPDF z) = fun z => (Real.sqrt (2 * Real.pi))⁻¹ * (z * Real.exp (-(1 / 2) * z ^ 2)) := by
      ext z; unfold stdNormalPDF; rw [show -(z ^ 2) / 2 = -(1 / 2) * z ^ 2 by ring]; ring
    rw [this]; exact hint0.const_mul _
  refine ⟨hint, ?_⟩
  have hneg := MeasureTheory.integral_neg_eq_self (fun z : ℝ => z * stdNormalPDF z) (volume : Measure ℝ)
  have hodd : (fun z : ℝ => (-z) * stdNormalPDF (-z)) = fun z => -(z * stdNormalPDF z) := by
    ext z; rw [stdNormalPDF_neg]; ring
  rw [hodd, integral_neg] at hneg; linarith

lemma stdNormalPDF_second_moment :
    Integrable (fun z : ℝ => z ^ 2 * stdNormalPDF z) volume ∧ ∫ z : ℝ, z ^ 2 * stdNormalPDF z = 1 := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hint2 : Integrable (fun z : ℝ => z ^ 2 * Real.exp (-(1 / 2) * z ^ 2)) volume := by
    simpa [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] using
      integrable_rpow_mul_exp_neg_mul_sq h12 (by norm_num : (-1 : ℝ) < 2)
  have hint0 : Integrable (fun z : ℝ => Real.exp (-(1 / 2) * z ^ 2)) volume := integrable_exp_neg_mul_sq h12
  have hint : Integrable (fun z : ℝ => z ^ 2 * stdNormalPDF z) volume := by
    have : (fun z : ℝ => z ^ 2 * stdNormalPDF z) = fun z => (Real.sqrt (2 * Real.pi))⁻¹ * (z ^ 2 * Real.exp (-(1 / 2) * z ^ 2)) := by
      ext z; unfold stdNormalPDF; rw [show -(z ^ 2) / 2 = -(1 / 2) * z ^ 2 by ring]; ring
    rw [this]; exact hint2.const_mul _
  refine ⟨hint, ?_⟩
  have hd : ∀ z : ℝ, HasDerivAt (fun x : ℝ => -x * Real.exp (-(1 / 2) * x ^ 2))
      ((z ^ 2 - 1) * Real.exp (-(1 / 2) * z ^ 2)) z := fun z => by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id z).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) (-z * Real.exp (-(1 / 2) * z ^ 2)) z := by
      have hp : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ 2) (-z) z := by
        convert (hasDerivAt_pow 2 z).const_mul (-(1 / 2)) using 1; ring
      convert hp.exp using 1; ring
    convert h1.mul h2 using 1; ring
  have hlim_top : Tendsto (fun x : ℝ => -x * Real.exp (-(1 / 2) * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-(1 / 2) * x ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; positivity) ?_
        (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hlb : (1 / 2) * x ^ 2 ≤ Real.exp ((1 / 2) * x ^ 2) := by linarith [Real.add_one_le_exp ((1 / 2) * x ^ 2)]
      have hinv : Real.exp (-(1 / 2) * x ^ 2) ≤ ((1 / 2) * x ^ 2)⁻¹ := by
        rw [show -(1 / 2) * x ^ 2 = -((1 / 2) * x ^ 2) by ring, Real.exp_neg]; exact inv_anti₀ (by positivity) hlb
      calc x * Real.exp (-(1 / 2) * x ^ 2) ≤ x * ((1 / 2) * x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by linarith)
        _ = 2 / id x := by dsimp only [id]; field_simp [show x ≠ 0 by linarith]
    have hneg : Tendsto (fun x : ℝ => -(x * Real.exp (-(1 / 2) * x ^ 2))) atTop (𝓝 0) := by simpa using h1.neg
    exact hneg.congr fun x => by simp
  have hlim_bot : Tendsto (fun x : ℝ => -x * Real.exp (-(1 / 2) * x ^ 2)) atBot (𝓝 0) := by
    have hcomp := hlim_top.comp tendsto_neg_atBot_atTop
    have hneg : Tendsto (fun x : ℝ => -(-(-x) * Real.exp (-(1 / 2) * (-x) ^ 2))) atBot (𝓝 0) := by simpa using hcomp.neg
    exact hneg.congr fun x => by simp
  have hdiff_int : Integrable (fun z : ℝ => (z ^ 2 - 1) * Real.exp (-(1 / 2) * z ^ 2)) volume := by
    have : (fun z : ℝ => (z ^ 2 - 1) * Real.exp (-(1 / 2) * z ^ 2)) =
        fun z => z ^ 2 * Real.exp (-(1 / 2) * z ^ 2) - Real.exp (-(1 / 2) * z ^ 2) := by ext z; ring
    rw [this]; exact hint2.sub hint0
  have hzero : ∫ z : ℝ, (z ^ 2 - 1) * Real.exp (-(1 / 2) * z ^ 2) = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hd hdiff_int hlim_bot hlim_top; simpa using h
  have heq : ∫ z : ℝ, z ^ 2 * Real.exp (-(1 / 2) * z ^ 2) = ∫ z : ℝ, Real.exp (-(1 / 2) * z ^ 2) := by
    have hsub : ∫ z : ℝ, (z ^ 2 - 1) * Real.exp (-(1 / 2) * z ^ 2) =
        (∫ z : ℝ, z ^ 2 * Real.exp (-(1 / 2) * z ^ 2)) - ∫ z : ℝ, Real.exp (-(1 / 2) * z ^ 2) := by
      rw [show (fun z : ℝ => (z ^ 2 - 1) * Real.exp (-(1 / 2) * z ^ 2)) =
          fun z => z ^ 2 * Real.exp (-(1 / 2) * z ^ 2) - Real.exp (-(1 / 2) * z ^ 2) by ext z; ring,
        integral_sub hint2 hint0]
    linarith
  have : (fun z : ℝ => z ^ 2 * stdNormalPDF z) = fun z => (Real.sqrt (2 * Real.pi))⁻¹ * (z ^ 2 * Real.exp (-(1 / 2) * z ^ 2)) := by
    ext z; unfold stdNormalPDF; rw [show -(z ^ 2) / 2 = -(1 / 2) * z ^ 2 by ring]; ring
  rw [this, integral_const_mul, heq, integral_gaussian (1 / 2), show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Gaussian expectation `E[h(μ + σ Z)]` for `Z ~ N(0, 1)`. -/
def gaussExpectH (μ σ : ℝ) : ℝ := ∫ z : ℝ, hFunc (μ + σ * z) * stdNormalPDF z

lemma gaussExpectH_bounds (μ σ : ℝ) : 0 ≤ gaussExpectH μ σ ∧ gaussExpectH μ σ ≤ 1 := by
  have hint : Integrable (fun z : ℝ => hFunc (μ + σ * z) * stdNormalPDF z) volume := by
    refine integrable_stdNormalPDF.mono'
      ((continuous_hFunc.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        continuous_stdNormalPDF).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hFunc_pos _).le (stdNormalPDF_pos z).le)]
    exact mul_le_of_le_one_left (stdNormalPDF_pos z).le (hFunc_le_one _)
  refine ⟨integral_nonneg fun z => mul_nonneg (hFunc_pos _).le (stdNormalPDF_pos z).le, ?_⟩
  rw [← integral_stdNormalPDF]
  exact integral_mono hint integrable_stdNormalPDF fun z => mul_le_of_le_one_left (stdNormalPDF_pos z).le (hFunc_le_one _)

/-- Quantitative Gaussian expectation bound `|E[h(μ + σ Z)] - 1| ≤ μ² + σ²`. -/
theorem abs_gaussExpectH_sub_one_le (μ σ : ℝ) : |gaussExpectH μ σ - 1| ≤ μ ^ 2 + σ ^ 2 := by
  have hb := gaussExpectH_bounds μ σ
  rw [abs_of_nonpos (by linarith [hb.2]), neg_sub]
  have hint_h : Integrable (fun z : ℝ => hFunc (μ + σ * z) * stdNormalPDF z) volume := by
    refine integrable_stdNormalPDF.mono'
      ((continuous_hFunc.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        continuous_stdNormalPDF).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hFunc_pos _).le (stdNormalPDF_pos z).le)]
    exact mul_le_of_le_one_left (stdNormalPDF_pos z).le (hFunc_le_one _)
  have hi0 : Integrable (fun z : ℝ => μ ^ 2 * stdNormalPDF z) volume := integrable_stdNormalPDF.const_mul _
  have hi1 : Integrable (fun z : ℝ => (2 * μ * σ) * (z * stdNormalPDF z)) volume := stdNormalPDF_first_moment.1.const_mul _
  have hi2 : Integrable (fun z : ℝ => σ ^ 2 * (z ^ 2 * stdNormalPDF z)) volume := stdNormalPDF_second_moment.1.const_mul _
  have h12 : Integrable (fun z : ℝ => μ ^ 2 * stdNormalPDF z + (2 * μ * σ) * (z * stdNormalPDF z)) volume := hi0.add hi1
  have heq : (fun z : ℝ => (μ + σ * z) ^ 2 * stdNormalPDF z) =
      fun z => (μ ^ 2 * stdNormalPDF z + (2 * μ * σ) * (z * stdNormalPDF z)) + σ ^ 2 * (z ^ 2 * stdNormalPDF z) := by
    ext z; ring
  have hquad_int : Integrable (fun z : ℝ => (μ + σ * z) ^ 2 * stdNormalPDF z) volume := by rw [heq]; exact h12.add hi2
  have hquad_val : ∫ z : ℝ, (μ + σ * z) ^ 2 * stdNormalPDF z = μ ^ 2 + σ ^ 2 := by
    rw [heq, integral_add h12 hi2, integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_stdNormalPDF, stdNormalPDF_first_moment.2, stdNormalPDF_second_moment.2]; ring
  have h1sub : 1 - gaussExpectH μ σ = ∫ z : ℝ, (1 - hFunc (μ + σ * z)) * stdNormalPDF z := by
    have h0 : 1 - gaussExpectH μ σ = (∫ z : ℝ, stdNormalPDF z) - ∫ z : ℝ, hFunc (μ + σ * z) * stdNormalPDF z := by
      rw [integral_stdNormalPDF]; rfl
    rw [h0, ← integral_sub integrable_stdNormalPDF hint_h]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  calc 1 - gaussExpectH μ σ = ∫ z : ℝ, (1 - hFunc (μ + σ * z)) * stdNormalPDF z := h1sub
    _ ≤ ∫ z : ℝ, (μ + σ * z) ^ 2 * stdNormalPDF z :=
        integral_mono (by
          have : (fun z : ℝ => (1 - hFunc (μ + σ * z)) * stdNormalPDF z) =
              fun z => stdNormalPDF z - hFunc (μ + σ * z) * stdNormalPDF z := by ext z; ring
          rw [this]; exact integrable_stdNormalPDF.sub hint_h)
          hquad_int (fun z => mul_le_mul_of_nonneg_right (one_sub_hFunc_le_sq _).2 (stdNormalPDF_pos z).le)
    _ = μ ^ 2 + σ ^ 2 := hquad_val

/-- Exact primitive reflecting marked kernel `M_prim(L; S, T) = M_co_C(L; S, T)`. -/
def primMarkedKernel (C L S T : ℝ) : ℝ :=
  jtTrumpet C (S + T) L * (1 / (2 * Real.pi)) *
    (gaussExpectH (L * T / (S + T)) (Real.sqrt (S * T / (C * (S + T)))) / T +
     gaussExpectH (L * S / (S + T)) (Real.sqrt (S * T / (C * (S + T)))) / S)

lemma primMarkedKernel_symm (C L S T : ℝ) : primMarkedKernel C L S T = primMarkedKernel C L T S := by
  unfold primMarkedKernel
  rw [add_comm S T, mul_comm S T, add_comm (gaussExpectH (L * T / (T + S)) _ / T)]

/-- Quantitative short-arc error for `T * M_prim(L; B - T, T)` (primitive part). -/
theorem abs_mul_primMarkedKernel_sub_le {C B L T : ℝ} (hC : 0 < C) (hB : 0 < B) (hT0 : 0 < T) (hTB : T < B) :
    |T * primMarkedKernel C L (B - T) T - jtTrumpet C B L / (2 * Real.pi)| ≤
      jtTrumpet C B L * ((1 / (2 * Real.pi)) * ((L * T / B) ^ 2 + T / C) + T / (2 * Real.pi * (B - T))) := by
  have hS : 0 < B - T := sub_pos.mpr hTB
  have hST : B - T + T = B := sub_add_cancel B T
  have hT_nn : 0 ≤ jtTrumpet C B L := by unfold jtTrumpet; positivity
  set σ : ℝ := Real.sqrt ((B - T) * T / (C * B))
  have hσ2 : σ ^ 2 = (B - T) * T / (C * B) := Real.sq_sqrt (by positivity)
  have hσ2_le : σ ^ 2 ≤ T / C := by
    rw [hσ2, div_le_div_iff₀ (by positivity) hC]
    nlinarith [mul_pos hC (sq_pos_of_pos hT0)]
  set g1 : ℝ := gaussExpectH (L * T / B) σ
  set g2 : ℝ := gaussExpectH (L * (B - T) / B) σ
  have hrew : T * primMarkedKernel C L (B - T) T - jtTrumpet C B L / (2 * Real.pi) =
      jtTrumpet C B L * ((1 / (2 * Real.pi)) * (g1 - 1) + (T / (2 * Real.pi * (B - T))) * g2) := by
    unfold primMarkedKernel; rw [hST]
    change T * (jtTrumpet C B L * (1 / (2 * Real.pi)) * (g1 / T + g2 / (B - T))) - jtTrumpet C B L / (2 * Real.pi) = _
    field_simp [hT0.ne', hS.ne', Real.pi_pos.ne']; ring
  rw [hrew, abs_mul, abs_of_nonneg hT_nn]
  refine mul_le_mul_of_nonneg_left ?_ hT_nn
  have h1 := abs_gaussExpectH_sub_one_le (L * T / B) σ
  have h2 := gaussExpectH_bounds (L * (B - T) / B) σ
  calc |(1 / (2 * Real.pi)) * (gaussExpectH (L * T / B) σ - 1) +
          (T / (2 * Real.pi * (B - T))) * gaussExpectH (L * (B - T) / B) σ|
      ≤ |(1 / (2 * Real.pi)) * (gaussExpectH (L * T / B) σ - 1)| +
          |(T / (2 * Real.pi * (B - T))) * gaussExpectH (L * (B - T) / B) σ| := abs_add_le _ _
    _ = (1 / (2 * Real.pi)) * |gaussExpectH (L * T / B) σ - 1| +
          (T / (2 * Real.pi * (B - T))) * gaussExpectH (L * (B - T) / B) σ := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)),
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ T / (2 * Real.pi * (B - T))), abs_of_nonneg h2.1]
    _ ≤ (1 / (2 * Real.pi)) * ((L * T / B) ^ 2 + T / C) + T / (2 * Real.pi * (B - T)) := by
        have ha : (1 / (2 * Real.pi)) * |gaussExpectH (L * T / B) σ - 1| ≤
            (1 / (2 * Real.pi)) * ((L * T / B) ^ 2 + T / C) :=
          mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
        have hb : (T / (2 * Real.pi * (B - T))) * gaussExpectH (L * (B - T) / B) σ ≤
            T / (2 * Real.pi * (B - T)) := by
          have := mul_le_mul_of_nonneg_left h2.2 (show 0 ≤ T / (2 * Real.pi * (B - T)) by positivity)
          rwa [mul_one] at this
        linarith

/-! ### Section 2: Full Reflecting NS Image Sum & Uniform Winding Error `|M_prim - M_geo| ≤ q_B T_C` -/

/-- Vacuum Dirac propagator `G_vac(x) = 1 / (4π sinh(x / 2))`. -/
def gVac (x : ℝ) : ℝ := 1 / (4 * Real.pi * Real.sinh (x / 2))

/-- Uniform reflecting NS image-tail constant `d₀(b₀) = 1 / (π (1 - e^{-b₀})(1 - e^{-b₀/2}))`. -/
def nsImageTailBound (b₀ : ℝ) : ℝ :=
  1 / (Real.pi * (1 - Real.exp (-b₀)) * (1 - Real.exp (-b₀ / 2)))

lemma nsImageTailBound_pos {b₀ : ℝ} (hb₀ : 0 < b₀) : 0 < nsImageTailBound b₀ := by
  unfold nsImageTailBound
  have h1 : Real.exp (-b₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : Real.exp (-b₀ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos zero_lt_one (mul_pos (mul_pos Real.pi_pos (sub_pos.mpr h1)) (sub_pos.mpr h2))

/-- Uniform bound on ALL non-primitive reflecting NS image partial sums `|G_prim - G_L| ≤ d₀(b₀) e^{-L/2}`
for every `0 < b₀ ≤ L`, `0 < x < L`, and every truncation `K : ℕ`.
Here `j = k` and `j = -k - 1` pair via oddness of `G_vac` with identical sign `(-1)^k`. -/
theorem ns_winding_tail_sum_le {b₀ L x : ℝ} (hb₀ : 0 < b₀) (hL : b₀ ≤ L) (hx0 : 0 < x) (hxL : x < L) (K : ℕ) :
    |∑ k ∈ Finset.Icc 1 K, ((-1 : ℝ) ^ k * gVac (x + (k : ℝ) * L) +
        (-1 : ℝ) ^ k * gVac ((k : ℝ) * L + (L - x)))| ≤
      nsImageTailBound b₀ * Real.exp (-L / 2) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hb₀ hL
  have h1m_b : 0 < 1 - Real.exp (-b₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1m_bh : 0 < 1 - Real.exp (-b₀ / 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hgVac_le : ∀ u : ℝ, b₀ ≤ u → gVac u ≤ Real.exp (-u / 2) / (2 * Real.pi * (1 - Real.exp (-b₀))) := fun u hu => by
    have hu_pos : 0 < u := lt_of_lt_of_le hb₀ hu
    have hsh_eq : 2 * Real.sinh (u / 2) = Real.exp (u / 2) * (1 - Real.exp (-u)) := by
      rw [Real.sinh_eq]
      have hmul : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(u / 2)) := by rw [← Real.exp_add]; congr 1; ring
      rw [mul_sub, mul_one, hmul]; ring
    have h1m_u : 1 - Real.exp (-b₀) ≤ 1 - Real.exp (-u) := by linarith [Real.exp_le_exp.mpr (show -u ≤ -b₀ by linarith)]
    have hsh_lb : Real.exp (u / 2) * (1 - Real.exp (-b₀)) ≤ 2 * Real.sinh (u / 2) := by
      rw [hsh_eq]; exact mul_le_mul_of_nonneg_left h1m_u (Real.exp_pos _).le
    have hsh_pos : 0 < 2 * Real.sinh (u / 2) := lt_of_lt_of_le (by positivity) hsh_lb
    unfold gVac
    rw [show 4 * Real.pi * Real.sinh (u / 2) = 2 * Real.pi * (2 * Real.sinh (u / 2)) by ring]
    calc 1 / (2 * Real.pi * (2 * Real.sinh (u / 2)))
        ≤ 1 / (2 * Real.pi * (Real.exp (u / 2) * (1 - Real.exp (-b₀)))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hsh_lb (by positivity))
      _ = Real.exp (-u / 2) / (2 * Real.pi * (1 - Real.exp (-b₀))) := by
          have hm : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
            rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
          field_simp [Real.pi_pos.ne', h1m_b.ne', (Real.exp_pos (u / 2)).ne']
          rw [show -(u / 2) = -u / 2 by ring]; exact hm.symm
  have hgVac_pos : ∀ u : ℝ, 0 < u → 0 < gVac u := fun u hu => by
    unfold gVac; have := lt_of_lt_of_le (half_pos hu) (le_sinh_of_nonneg (half_pos hu).le); positivity
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      |(-1 : ℝ) ^ k * gVac (x + (k : ℝ) * L) + (-1 : ℝ) ^ k * gVac ((k : ℝ) * L + (L - x))| ≤
        (1 / (Real.pi * (1 - Real.exp (-b₀)))) * (Real.exp (-L / 2)) ^ k := fun k hk => by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hu1 : b₀ ≤ x + (k : ℝ) * L := by nlinarith
    have hu2 : b₀ ≤ (k : ℝ) * L + (L - x) := by nlinarith
    have he_k : Real.exp (-((k : ℝ) * L) / 2) = (Real.exp (-L / 2)) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have he1 : Real.exp (-(x + (k : ℝ) * L) / 2) ≤ (Real.exp (-L / 2)) ^ k := by
      rw [← he_k]; exact Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-((k : ℝ) * L + (L - x)) / 2) ≤ (Real.exp (-L / 2)) ^ k := by
      rw [← he_k]; exact Real.exp_le_exp.mpr (by linarith)
    have ha1 := (hgVac_le _ hu1).trans (div_le_div_of_nonneg_right he1 (by positivity))
    have ha2 := (hgVac_le _ hu2).trans (div_le_div_of_nonneg_right he2 (by positivity))
    calc |(-1 : ℝ) ^ k * gVac (x + (k : ℝ) * L) + (-1 : ℝ) ^ k * gVac ((k : ℝ) * L + (L - x))|
        ≤ |(-1 : ℝ) ^ k * gVac (x + (k : ℝ) * L)| + |(-1 : ℝ) ^ k * gVac ((k : ℝ) * L + (L - x))| := abs_add_le _ _
      _ = gVac (x + (k : ℝ) * L) + gVac ((k : ℝ) * L + (L - x)) := by
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (hgVac_pos _ (by linarith : 0 < x + (k : ℝ) * L)),
            abs_of_pos (hgVac_pos _ (by linarith : 0 < (k : ℝ) * L + (L - x)))]
      _ ≤ (Real.exp (-L / 2)) ^ k / (2 * Real.pi * (1 - Real.exp (-b₀))) +
          (Real.exp (-L / 2)) ^ k / (2 * Real.pi * (1 - Real.exp (-b₀))) := add_le_add ha1 ha2
      _ = (1 / (Real.pi * (1 - Real.exp (-b₀)))) * (Real.exp (-L / 2)) ^ k := by field_simp [Real.pi_pos.ne', h1m_b.ne']; ring
  set r : ℝ := Real.exp (-L / 2)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : ∑ k ∈ Finset.Icc 1 K, r ^ k ≤ r / (1 - Real.exp (-b₀ / 2)) := by
    have hstep : ∀ n : ℕ, (1 - r) * ∑ k ∈ Finset.Icc 1 n, r ^ k = if n = 0 then 0 else r - r ^ (n + 1) := fun n => by
      induction n with
      | zero => simp
      | succ m ih =>
        have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), mul_add, ih]
        cases m <;> simp <;> ring
    have hmul : (1 - r) * ∑ k ∈ Finset.Icc 1 K, r ^ k ≤ r := by
      rw [hstep K]; split_ifs
      · exact hr0.le
      · linarith [pow_pos hr0 (K + 1)]
    have hle1 : ∑ k ∈ Finset.Icc 1 K, r ^ k ≤ r / (1 - r) := (le_div_iff₀ (sub_pos.mpr hr1)).mpr (by linarith)
    exact hle1.trans (div_le_div_of_nonneg_left hr0.le h1m_bh (by linarith [Real.exp_le_exp.mpr (show -L / 2 ≤ -b₀ / 2 by linarith)]))
  calc |∑ k ∈ Finset.Icc 1 K, _|
      ≤ ∑ k ∈ Finset.Icc 1 K, |(-1 : ℝ) ^ k * gVac (x + (k : ℝ) * L) + (-1 : ℝ) ^ k * gVac ((k : ℝ) * L + (L - x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 / (Real.pi * (1 - Real.exp (-b₀)))) * r ^ k := Finset.sum_le_sum hterm
    _ = (1 / (Real.pi * (1 - Real.exp (-b₀)))) * ∑ k ∈ Finset.Icc 1 K, r ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (Real.pi * (1 - Real.exp (-b₀)))) * (r / (1 - Real.exp (-b₀ / 2))) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = nsImageTailBound b₀ * Real.exp (-L / 2) := by unfold nsImageTailBound; dsimp only [r]; field_simp [Real.pi_pos.ne', h1m_b.ne', h1m_bh.ne']

/-- Uniform full-winding error constant `q_B = (d₀(b₀) / B) exp(B / (24 C))`. -/
def windingErrorConst (C b₀ B : ℝ) : ℝ :=
  (nsImageTailBound b₀ / B) * Real.exp (B / (24 * C))

lemma windingErrorConst_pos {C b₀ B : ℝ} (hb₀ : 0 < b₀) (hB : 0 < B) : 0 < windingErrorConst C b₀ B := by
  unfold windingErrorConst; have := nsImageTailBound_pos hb₀; positivity

/-- Physical FK boundary-particle mass envelope `W_mass(L; S, T)`. -/
def fkMassBound (C L S T : ℝ) : ℝ :=
  (2 * Real.sinh (L / 2) / (S + T)) * jtTrumpet C (S + T) L *
    Real.exp ((S ^ 2 - S * T + T ^ 2) / (24 * C * (S + T)))

/-- Uniform full-winding kernel error `|M_prim - M_geo| ≤ q_B T_C(B, L)` from
the NS image-tail bound `d₀(b₀) e^{-L/2}` and FK mass envelope `fkMassBound`. -/
theorem abs_prim_sub_geo_le {C b₀ L S T M_geo W_mass : ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hL : 0 < L) (hS : 0 < S) (hT : 0 < T)
    (hW_le : W_mass ≤ fkMassBound C L S T)
    (hdiff : |primMarkedKernel C L S T - M_geo| ≤ nsImageTailBound b₀ * Real.exp (-L / 2) * W_mass) :
    |primMarkedKernel C L S T - M_geo| ≤ windingErrorConst C b₀ (S + T) * jtTrumpet C (S + T) L := by
  have hB : 0 < S + T := add_pos hS hT
  have hd0 : 0 < nsImageTailBound b₀ := nsImageTailBound_pos hb₀
  have hT_nn : 0 ≤ jtTrumpet C (S + T) L := by unfold jtTrumpet; positivity
  have hsinh_le : Real.exp (-L / 2) * (2 * Real.sinh (L / 2)) ≤ 1 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-L / 2) * Real.exp (L / 2) = 1 := by
      rw [← Real.exp_add, show -L / 2 + L / 2 = 0 by ring, Real.exp_zero]
    have h2 : 0 < Real.exp (-L / 2) * Real.exp (-(L / 2)) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    linarith [show Real.exp (-L / 2) * (2 * ((Real.exp (L / 2) - Real.exp (-(L / 2))) / 2)) =
      Real.exp (-L / 2) * Real.exp (L / 2) - Real.exp (-L / 2) * Real.exp (-(L / 2)) by ring]
  have hexp_le : Real.exp ((S ^ 2 - S * T + T ^ 2) / (24 * C * (S + T))) ≤ Real.exp ((S + T) / (24 * C)) := by
    apply Real.exp_le_exp.mpr
    rw [show (S + T) / (24 * C) = (S + T) ^ 2 / (24 * C * (S + T)) by field_simp [hC.ne', hB.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hsh_nn : 0 ≤ 2 * Real.sinh (L / 2) := by linarith [le_sinh_of_nonneg (half_pos hL).le]
  calc |primMarkedKernel C L S T - M_geo|
      ≤ nsImageTailBound b₀ * Real.exp (-L / 2) * fkMassBound C L S T :=
        hdiff.trans (mul_le_mul_of_nonneg_left hW_le (by positivity))
    _ = (nsImageTailBound b₀ / (S + T)) * (Real.exp (-L / 2) * (2 * Real.sinh (L / 2))) *
          jtTrumpet C (S + T) L * Real.exp ((S ^ 2 - S * T + T ^ 2) / (24 * C * (S + T))) := by
        unfold fkMassBound; ring
    _ ≤ (nsImageTailBound b₀ / (S + T)) * 1 * jtTrumpet C (S + T) L * Real.exp ((S + T) / (24 * C)) := by
        have h1 : (nsImageTailBound b₀ / (S + T)) * (Real.exp (-L / 2) * (2 * Real.sinh (L / 2))) ≤
            (nsImageTailBound b₀ / (S + T)) * 1 := mul_le_mul_of_nonneg_left hsinh_le (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hT_nn
        exact mul_le_mul h2 hexp_le (Real.exp_pos _).le (by positivity)
    _ = windingErrorConst C b₀ (S + T) * jtTrumpet C (S + T) L := by unfold windingErrorConst; ring

/-- Full geometric marked kernel short-arc bound for any `M_geo` obeying the uniform
winding error `|M_geo - M_prim| ≤ q_B T_C(B, L)`. -/
theorem abs_mul_geoKernel_sub_le {C b₀ B L T M_geo : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hT0 : 0 < T) (hTB : T < B)
    (hwind : |M_geo - primMarkedKernel C L (B - T) T| ≤ windingErrorConst C b₀ B * jtTrumpet C B L) :
    |T * M_geo - jtTrumpet C B L / (2 * Real.pi)| ≤
      jtTrumpet C B L * ((1 / (2 * Real.pi)) * ((L * T / B) ^ 2 + T / C) +
        T / (2 * Real.pi * (B - T)) + T * windingErrorConst C b₀ B) := by
  have hprim := abs_mul_primMarkedKernel_sub_le (L := L) hC hB hT0 hTB
  have h1 : |T * (M_geo - primMarkedKernel C L (B - T) T)| ≤ T * (windingErrorConst C b₀ B * jtTrumpet C B L) := by
    rw [abs_mul, abs_of_nonneg hT0.le]; exact mul_le_mul_of_nonneg_left hwind hT0.le
  have htri : |T * M_geo - jtTrumpet C B L / (2 * Real.pi)| ≤
      |T * (M_geo - primMarkedKernel C L (B - T) T)| + |T * primMarkedKernel C L (B - T) T - jtTrumpet C B L / (2 * Real.pi)| := by
    rw [show T * M_geo - jtTrumpet C B L / (2 * Real.pi) =
      T * (M_geo - primMarkedKernel C L (B - T) T) + (T * primMarkedKernel C L (B - T) T - jtTrumpet C B L / (2 * Real.pi)) by ring]
    exact abs_add_le _ _
  linarith

/-! ### Section 3: Common Marked/Empty Annular Covariance Residues (Both Orientations) -/

/-- Marked/empty annular covariance `C_FZ(S, T; β) = ∫_{b₀}^∞ b Z_Dir(b) T_C(β, b) M(b; S, T) db`. -/
def annularCFZ (C b₀ β : ℝ) (Z_Dir : ℝ → ℝ) (M_ker : ℝ → ℝ → ℝ → ℝ) (S T : ℝ) : ℝ :=
  ∫ b in Ioi b₀, b * Z_Dir b * jtTrumpet C β b * M_ker b S T

/-- Empty/empty annular pair covariance `C_{Z_B, Z_β} = ∫_{b₀}^∞ b Z_Dir(b) T_C(B, b) T_C(β, b) db`. -/
def annularCZZPair (C b₀ B β : ℝ) (Z_Dir : ℝ → ℝ) : ℝ :=
  ∫ b in Ioi b₀, b * Z_Dir b * jtTrumpet C B b * jtTrumpet C β b

private lemma integrableOn_poly5_gaussian {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ 5 * Real.exp (-a * x ^ 2 + d * x)) (Ioi 0) volume := by
  refine ((integrableOn_cubicGaussian_Ioi ha (show 0 ≤ d + 1 by linarith)).const_mul 2).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : (1 + x) ^ 2 ≤ 2 * Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx.le 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; nlinarith
  have hexp : Real.exp x * Real.exp (-a * x ^ 2 + d * x) = Real.exp (-a * x ^ 2 + (d + 1) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + x) ^ 5 * Real.exp (-a * x ^ 2 + d * x)
      = (1 + x) ^ 3 * (1 + x) ^ 2 * Real.exp (-a * x ^ 2 + d * x) := by ring
    _ ≤ (1 + x) ^ 3 * (2 * Real.exp x) * Real.exp (-a * x ^ 2 + d * x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.exp_pos _).le
    _ = 2 * ((1 + x) ^ 3 * (Real.exp x * Real.exp (-a * x ^ 2 + d * x))) := by ring
    _ = 2 * ((1 + x) ^ 3 * Real.exp (-a * x ^ 2 + (d + 1) * x)) := by rw [hexp]

/-- Common annular covariance short-arc limit `T * C_FZ(B - T, T; β) → C_{Z_B, Z_β} / (2π)`
valid uniformly for BOTH `M_co = M_prim` and full `M_geo`. -/
theorem mul_annularCFZ_right_tendsto {C b₀ B β Z₀ : ℝ} {Z_Dir : ℝ → ℝ} {M_ker : ℝ → ℝ → ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hB : 0 < B) (hβ : 0 < β) (hZ₀ : 0 ≤ Z₀)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀)
    (hM_meas : ∀ S T : ℝ, 0 < S → 0 < T → AEStronglyMeasurable (fun b => M_ker b S T) (volume.restrict (Ioi b₀)))
    (hM_wind : ∀ b ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
      |M_ker b S T - primMarkedKernel C b S T| ≤ windingErrorConst C b₀ B * jtTrumpet C B b) :
    Tendsto (fun T : ℝ => T * annularCFZ C b₀ β Z_Dir M_ker (B - T) T) (𝓝[>] 0)
      (𝓝 (annularCZZPair C b₀ B β Z_Dir / (2 * Real.pi))) := by
  set a_g : ℝ := C / (2 * B) + C / (2 * β)
  have ha_g : 0 < a_g := by dsimp only [a_g]; positivity
  set pref : ℝ := Real.sqrt (C / (2 * Real.pi * B)) * Real.sqrt (C / (2 * Real.pi * β))
  have hpref_nn : 0 ≤ pref := by positivity
  have hTT_eq : ∀ b : ℝ, jtTrumpet C B b * jtTrumpet C β b = pref * Real.exp (-a_g * b ^ 2) := fun b => by
    unfold jtTrumpet; dsimp only [pref, a_g]
    rw [show -a_g * b ^ 2 = (-C * b ^ 2 / (2 * B)) + (-C * b ^ 2 / (2 * β)) by dsimp only [a_g]; ring, Real.exp_add]; ring
  have hM_maj : IntegrableOn (fun b : ℝ => (Z₀ * pref) * ((1 + b) ^ 3 * Real.exp (-a_g * b ^ 2 + 0 * b))) (Ioi b₀) volume :=
    IntegrableOn.mono_set ((integrableOn_cubicGaussian_Ioi ha_g le_rfl).const_mul (Z₀ * pref)) (Ioi_subset_Ioi hb₀.le)
  have hpair_int : IntegrableOn (fun b : ℝ => b * Z_Dir b * jtTrumpet C B b * jtTrumpet C β b) (Ioi b₀) volume := by
    refine hM_maj.mono' (((continuous_id.aestronglyMeasurable.mul hZ_meas).mul
      (by unfold jtTrumpet; fun_prop : Continuous _).aestronglyMeasurable).mul
      (by unfold jtTrumpet; fun_prop : Continuous _).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : b₀ < b)
    have hb0 : 0 < b := lt_trans hb₀ hb
    have hT1 : 0 ≤ jtTrumpet C B b := by unfold jtTrumpet; positivity
    have hT2 : 0 ≤ jtTrumpet C β b := by unfold jtTrumpet; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb0.le (hZ_bd b hb).1) hT1) hT2),
      mul_assoc (b * Z_Dir b), hTT_eq b, zero_mul, add_zero]
    have h1 : b * Z_Dir b ≤ (1 + b) ^ 3 * Z₀ := mul_le_mul (by nlinarith [sq_nonneg b]) (hZ_bd b hb).2 (hZ_bd b hb).1 (by positivity)
    calc b * Z_Dir b * (pref * Real.exp (-a_g * b ^ 2))
        ≤ ((1 + b) ^ 3 * Z₀) * (pref * Real.exp (-a_g * b ^ 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Z₀ * pref * ((1 + b) ^ 3 * Real.exp (-a_g * b ^ 2)) := by ring
  have hM_val_nn : 0 ≤ ∫ b in Ioi b₀, (Z₀ * pref) * ((1 + b) ^ 3 * Real.exp (-a_g * b ^ 2 + 0 * b)) :=
    setIntegral_nonneg measurableSet_Ioi fun b hb => by have : 0 < b := lt_trans hb₀ hb; positivity
  set M_int : ℝ := ∫ b in Ioi b₀, (Z₀ * pref) * ((1 + b) ^ 3 * Real.exp (-a_g * b ^ 2 + 0 * b))
  have herr_tend : Tendsto (fun T : ℝ =>
      T * (M_int * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun T : ℝ =>
        T * (M_int * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ herr_tend)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hB)] with T hT
  have hT0 : 0 < T := hT.1
  have hTB2 : T < B / 2 := hT.2
  have hTB : T < B := by linarith
  have hBT : B / 2 < B - T := by linarith
  have hS0 : 0 < B - T := sub_pos.mpr hTB
  have hpt_err : ∀ b ∈ Ioi b₀,
      ‖b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T - jtTrumpet C B b / (2 * Real.pi))‖ ≤
        (T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B)) *
          ((Z₀ * pref) * ((1 + b) ^ 3 * Real.exp (-a_g * b ^ 2 + 0 * b))) := fun b hb => by
    have hb0 : 0 < b := lt_trans hb₀ hb
    have hTβ : 0 ≤ jtTrumpet C β b := by unfold jtTrumpet; positivity
    have hgeo := abs_mul_geoKernel_sub_le (b₀ := b₀) (L := b) hC hB hT0 hTB (hM_wind b hb (B - T) T hS0 hT0 (sub_add_cancel B T))
    have hcoeff : (1 / (2 * Real.pi)) * ((b * T / B) ^ 2 + T / C) + T / (2 * Real.pi * (B - T)) + T * windingErrorConst C b₀ B ≤
        T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B) * (1 + b) ^ 2 := by
      have h1b : (1 : ℝ) ≤ (1 + b) ^ 2 := by nlinarith
      have hb2 : b ^ 2 ≤ (1 + b) ^ 2 := by nlinarith
      have hdiv : T / (2 * Real.pi * (B - T)) ≤ T / (2 * Real.pi * (B / 2)) :=
        div_le_div_of_nonneg_left hT0.le (by positivity) (by nlinarith [Real.pi_pos])
      have hA : (1 / (2 * Real.pi)) * (b * T / B) ^ 2 ≤ T * (1 / (2 * Real.pi * B ^ 2) * T) * (1 + b) ^ 2 := by
        rw [show (1 / (2 * Real.pi)) * (b * T / B) ^ 2 = T * (1 / (2 * Real.pi * B ^ 2) * T) * b ^ 2 by field_simp [Real.pi_pos.ne', hB.ne']]
        exact mul_le_mul_of_nonneg_left hb2 (by positivity)
      have hRest : (1 / (2 * Real.pi)) * (T / C) + T / (2 * Real.pi * (B - T)) + T * windingErrorConst C b₀ B ≤
          T * (1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B) * (1 + b) ^ 2 := by
        have hsum : (1 / (2 * Real.pi)) * (T / C) + T / (2 * Real.pi * (B - T)) + T * windingErrorConst C b₀ B ≤
            T * (1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B) := by
          have : (1 / (2 * Real.pi)) * (T / C) + T / (2 * Real.pi * (B / 2)) + T * windingErrorConst C b₀ B =
              T * (1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B) := by
            field_simp [Real.pi_pos.ne', hC.ne', hB.ne']
          linarith
        have hw := windingErrorConst_pos (C := C) hb₀ hB
        exact hsum.trans (le_mul_of_one_le_right (by positivity) h1b)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hb0.le (hZ_bd b hb).1) hTβ)]
    have h1 := mul_le_mul_of_nonneg_left (hgeo.trans (mul_le_mul_of_nonneg_left hcoeff (by unfold jtTrumpet; positivity)))
      (mul_nonneg (mul_nonneg hb0.le (hZ_bd b hb).1) hTβ)
    have h2 : b * Z_Dir b * jtTrumpet C β b * jtTrumpet C B b ≤ (1 + b) * Z₀ * pref * Real.exp (-a_g * b ^ 2) := by
      rw [mul_assoc (b * Z_Dir b), mul_comm (jtTrumpet C β b), hTT_eq b]
      have hbz : b * Z_Dir b ≤ (1 + b) * Z₀ := mul_le_mul (by linarith) (hZ_bd b hb).2 (hZ_bd b hb).1 (by linarith)
      calc b * Z_Dir b * (pref * Real.exp (-a_g * b ^ 2)) ≤ ((1 + b) * Z₀) * (pref * Real.exp (-a_g * b ^ 2)) :=
            mul_le_mul_of_nonneg_right hbz (by positivity)
        _ = (1 + b) * Z₀ * pref * Real.exp (-a_g * b ^ 2) := by ring
    have hw := windingErrorConst_pos (C := C) hb₀ hB
    set C_T := T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B)
    have hCT_nn : 0 ≤ C_T := by dsimp only [C_T]; positivity
    calc b * Z_Dir b * jtTrumpet C β b * |T * M_ker b (B - T) T - jtTrumpet C B b / (2 * Real.pi)|
        ≤ (b * Z_Dir b * jtTrumpet C β b * jtTrumpet C B b) * (C_T * (1 + b) ^ 2) := by linarith
      _ ≤ ((1 + b) * Z₀ * pref * Real.exp (-a_g * b ^ 2)) * (C_T * (1 + b) ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C_T * ((Z₀ * pref) * ((1 + b) ^ 3 * Real.exp (-a_g * b ^ 2 + 0 * b))) := by rw [zero_mul, add_zero]; ring
  set C_T := T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B)
  have hdiff_int : IntegrableOn (fun b => b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T - jtTrumpet C B b / (2 * Real.pi))) (Ioi b₀) volume :=
    (hM_maj.const_mul C_T).mono'
      ((((continuous_id.aestronglyMeasurable.mul hZ_meas).mul (by unfold jtTrumpet; fun_prop : Continuous _).aestronglyMeasurable)).mul
        (((hM_meas (B - T) T hS0 hT0).const_mul T).sub (by unfold jtTrumpet; fun_prop : Continuous fun b : ℝ => jtTrumpet C B b / (2 * Real.pi)).aestronglyMeasurable))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt_err))
  have hM_int : IntegrableOn (fun b => b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T)) (Ioi b₀) volume := by
    have heq : (fun b => b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T)) =
        fun b => b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T - jtTrumpet C B b / (2 * Real.pi)) +
          (b * Z_Dir b * jtTrumpet C B b * jtTrumpet C β b) / (2 * Real.pi) := by ext b; ring
    rw [heq]; exact hdiff_int.add (hpair_int.div_const _)
  have hrew_int : T * annularCFZ C b₀ β Z_Dir M_ker (B - T) T - annularCZZPair C b₀ B β Z_Dir / (2 * Real.pi) =
      ∫ b in Ioi b₀, b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T - jtTrumpet C B b / (2 * Real.pi)) := by
    unfold annularCFZ annularCZZPair
    rw [← integral_const_mul, ← integral_div]
    have h1 : ∫ b in Ioi b₀, T * (b * Z_Dir b * jtTrumpet C β b * M_ker b (B - T) T) =
        ∫ b in Ioi b₀, b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T) :=
      setIntegral_congr_fun measurableSet_Ioi fun b _ => by ring
    rw [h1, ← integral_sub hM_int (hpair_int.div_const _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun b _ => by ring
  rw [norm_norm, hrew_int]
  calc ‖∫ b in Ioi b₀, b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T - jtTrumpet C B b / (2 * Real.pi))‖
      ≤ ∫ b in Ioi b₀, ‖b * Z_Dir b * jtTrumpet C β b * (T * M_ker b (B - T) T - jtTrumpet C B b / (2 * Real.pi))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ b in Ioi b₀, C_T * ((Z₀ * pref) * ((1 + b) ^ 3 * Real.exp (-a_g * b ^ 2 + 0 * b))) :=
        setIntegral_mono_on hdiff_int.norm (hM_maj.const_mul C_T) measurableSet_Ioi hpt_err
    _ = T * (M_int * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B)) := by
        rw [integral_const_mul]; dsimp only [C_T, M_int]; ring

/-- Reversed orientation `(T, B - T)` common annular covariance short-arc limit. -/
theorem mul_annularCFZ_left_tendsto {C b₀ B β Z₀ : ℝ} {Z_Dir : ℝ → ℝ} {M_ker : ℝ → ℝ → ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hB : 0 < B) (hβ : 0 < β) (hZ₀ : 0 ≤ Z₀)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀)
    (hM_meas : ∀ S T : ℝ, 0 < S → 0 < T → AEStronglyMeasurable (fun b => M_ker b S T) (volume.restrict (Ioi b₀)))
    (hM_wind : ∀ b ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
      |M_ker b S T - primMarkedKernel C b S T| ≤ windingErrorConst C b₀ B * jtTrumpet C B b) :
    Tendsto (fun T : ℝ => T * annularCFZ C b₀ β Z_Dir M_ker T (B - T)) (𝓝[>] 0)
      (𝓝 (annularCZZPair C b₀ B β Z_Dir / (2 * Real.pi))) := by
  have hswap := mul_annularCFZ_right_tendsto (M_ker := fun b S T => M_ker b T S)
    hC hb₀ hB hβ hZ₀ hZ_meas hZ_bd
    (fun S T hS hT => hM_meas T S hT hS)
    (fun b hb S T hS hT hST => by
      rw [primMarkedKernel_symm C b S T]; exact hM_wind b hb T S hT hS (by linarith))
  exact hswap

/-- Co-moving annular covariance short-arc limits (`M_co = primMarkedKernel`) in both orientations. -/
theorem mul_annularCFZ_co_both_tendsto {C b₀ B β Z₀ : ℝ} {Z_Dir : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hB : 0 < B) (hβ : 0 < β) (hZ₀ : 0 ≤ Z₀)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) :
    Tendsto (fun T : ℝ => T * annularCFZ C b₀ β Z_Dir (primMarkedKernel C) (B - T) T) (𝓝[>] 0)
      (𝓝 (annularCZZPair C b₀ B β Z_Dir / (2 * Real.pi))) ∧
    Tendsto (fun T : ℝ => T * annularCFZ C b₀ β Z_Dir (primMarkedKernel C) T (B - T)) (𝓝[>] 0)
      (𝓝 (annularCZZPair C b₀ B β Z_Dir / (2 * Real.pi))) := by
  have hmeas : ∀ S T : ℝ, 0 < S → 0 < T → AEStronglyMeasurable (fun b => primMarkedKernel C b S T) (volume.restrict (Ioi b₀)) :=
    fun S T _ _ => by
      have hge : ∀ c σ : ℝ, Continuous (fun b : ℝ => gaussExpectH (b * c) σ) := fun c σ =>
        continuous_of_dominated (μ := volume) (bound := stdNormalPDF)
          (fun b => ((continuous_hFunc.comp ((continuous_const.add (continuous_const.mul continuous_id)))).mul
            continuous_stdNormalPDF).aestronglyMeasurable)
          (fun b => Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (mul_nonneg (hFunc_pos _).le (stdNormalPDF_pos z).le)]
            exact mul_le_of_le_one_left (stdNormalPDF_pos z).le (hFunc_le_one _))
          integrable_stdNormalPDF
          (Eventually.of_forall fun z => (continuous_hFunc.comp ((continuous_id.mul continuous_const).add continuous_const)).mul continuous_const)
      have hc : Continuous (fun b : ℝ => primMarkedKernel C b S T) := by
        unfold primMarkedKernel
        have h1 : Continuous (fun b : ℝ => jtTrumpet C (S + T) b) := by unfold jtTrumpet; fun_prop
        have h2 : Continuous (fun b : ℝ => gaussExpectH (b * (T / (S + T))) (Real.sqrt (S * T / (C * (S + T)))) / T) :=
          (hge (T / (S + T)) _).div_const T
        have h3 : Continuous (fun b : ℝ => gaussExpectH (b * (S / (S + T))) (Real.sqrt (S * T / (C * (S + T)))) / S) :=
          (hge (S / (S + T)) _).div_const S
        have h2' : Continuous (fun b : ℝ => gaussExpectH (b * T / (S + T)) (Real.sqrt (S * T / (C * (S + T)))) / T) := by
          simpa [mul_div_assoc] using h2
        have h3' : Continuous (fun b : ℝ => gaussExpectH (b * S / (S + T)) (Real.sqrt (S * T / (C * (S + T)))) / S) := by
          simpa [mul_div_assoc] using h3
        exact (h1.mul continuous_const).mul (h2'.add h3')
      exact hc.aestronglyMeasurable
  have hwind : ∀ b ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
      |primMarkedKernel C b S T - primMarkedKernel C b S T| ≤ windingErrorConst C b₀ B * jtTrumpet C B b :=
    fun b _ _ _ _ _ _ => by
      rw [sub_self, abs_zero]
      have := windingErrorConst_pos (C := C) hb₀ hB
      have : 0 ≤ jtTrumpet C B b := by unfold jtTrumpet; positivity
      positivity
  exact ⟨mul_annularCFZ_right_tendsto hC hb₀ hB hβ hZ₀ hZ_meas hZ_bd hmeas hwind,
         mul_annularCFZ_left_tendsto hC hb₀ hB hβ hZ₀ hZ_meas hZ_bd hmeas hwind⟩

/-- Exact cancellation of the marked/empty annular covariance difference `T * (C_FZ^{grav} - C_FZ^{co}) → 0`
in both ordered orientations. -/
theorem mul_annularCFZ_diff_both_tendsto_zero {C b₀ B β Z₀ : ℝ} {Z_Dir : ℝ → ℝ} {M_geo : ℝ → ℝ → ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hB : 0 < B) (hβ : 0 < β) (hZ₀ : 0 ≤ Z₀)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀)
    (hM_meas : ∀ S T : ℝ, 0 < S → 0 < T → AEStronglyMeasurable (fun b => M_geo b S T) (volume.restrict (Ioi b₀)))
    (hM_wind : ∀ b ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
      |M_geo b S T - primMarkedKernel C b S T| ≤ windingErrorConst C b₀ B * jtTrumpet C B b) :
    Tendsto (fun T : ℝ => T * (annularCFZ C b₀ β Z_Dir M_geo (B - T) T - annularCFZ C b₀ β Z_Dir (primMarkedKernel C) (B - T) T)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun T : ℝ => T * (annularCFZ C b₀ β Z_Dir M_geo T (B - T) - annularCFZ C b₀ β Z_Dir (primMarkedKernel C) T (B - T))) (𝓝[>] 0) (𝓝 0) := by
  have hco := mul_annularCFZ_co_both_tendsto hC hb₀ hB hβ hZ₀ hZ_meas hZ_bd
  have hgrR := mul_annularCFZ_right_tendsto hC hb₀ hB hβ hZ₀ hZ_meas hZ_bd hM_meas hM_wind
  have hgrL := mul_annularCFZ_left_tendsto hC hb₀ hB hβ hZ₀ hZ_meas hZ_bd hM_meas hM_wind
  refine ⟨?_, ?_⟩
  · simpa [mul_sub] using hgrR.sub hco.1
  · simpa [mul_sub] using hgrL.sub hco.2

/-! ### Section 4: Full-Domain Handle Short-Arc Residue `T * g_F^{grav} → g_Z(B) / (2π)` (Both Orientations) -/

/-- Real unmarked handle mean `g_Z(B) = ν_top ∫_{b₀}^∞ L T_C(B, L) D_int(L) dL`. -/
def realUnmarkedHandle (C b₀ B : ℝ) (D_int : ℝ → ℝ) : ℝ :=
  nuTop * ∫ L in Ioi b₀, L * jtTrumpet C B L * D_int L

/-- Real marked handle mean `g_F^{grav}(S, T) = ν_top ∫_{b₀}^∞ L H_int(L, S, T) dL`. -/
def realMarkedHandle (b₀ : ℝ) (H_int : ℝ → ℝ → ℝ → ℝ) (S T : ℝ) : ℝ :=
  nuTop * ∫ L in Ioi b₀, L * H_int L S T

private lemma realMarkedHandle_pt_err {C b₀ B K η T L D_L P0_L P1_L M_L H_L : ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hB : 0 < B) (hK : 0 ≤ K)
    (hT0 : 0 < T) (hTB2 : T < B / 2) (hL : b₀ < L)
    (hP0_nn : 0 ≤ P0_L) (hP1_nn : 0 ≤ P1_L)
    (hP_bd : P0_L + P1_L ≤ K * wpVolume11 L * Real.exp (η * L))
    (hD_bd : |D_L| ≤ P0_L)
    (hM_wind : |M_L - primMarkedKernel C L (B - T) T| ≤ windingErrorConst C b₀ B * jtTrumpet C B L)
    (hH_decomp : |H_L - D_L * M_L| ≤ P1_L * fkMassBound C L (B - T) T) :
    let a_h := C / (2 * B)
    let Keff := K * ((1 + 4 * Real.pi ^ 2) / 48)
    let pref := Real.sqrt (C / (2 * Real.pi * B))
    let C_T := T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) +
      windingErrorConst C b₀ B + Real.exp (B / (24 * C)) / B)
    ‖L * (T * H_L - jtTrumpet C B L * D_L / (2 * Real.pi))‖ ≤
      C_T * ((Keff * pref) * ((1 + L) ^ 5 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))) := by
  intro a_h Keff pref C_T
  have hL0 : 0 < L := lt_trans hb₀ hL
  have hTB : T < B := by linarith
  have hKeff : 0 ≤ Keff := mul_nonneg hK (by positivity)
  have hpref_nn : 0 ≤ pref := Real.sqrt_nonneg _
  have hT_nn : 0 ≤ jtTrumpet C B L := by unfold jtTrumpet; positivity
  have hT_eq : jtTrumpet C B L = pref * Real.exp (-a_h * L ^ 2) := by
    unfold jtTrumpet; dsimp only [pref, a_h]; congr 2; ring
  have hP_quad : P0_L + P1_L ≤ Keff * (1 + L) ^ 2 * Real.exp (η * L) :=
    hP_bd.trans (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wpVolume11_le_quad hL0.le) hK) (Real.exp_pos (η * L)).le
      simpa [Keff, mul_assoc] using h1)
  have hP0_le : P0_L ≤ Keff * (1 + L) ^ 2 * Real.exp (η * L) := (le_add_of_nonneg_right hP1_nn).trans hP_quad
  have hP1_le : P1_L ≤ Keff * (1 + L) ^ 2 * Real.exp (η * L) := (le_add_of_nonneg_left hP0_nn).trans hP_quad
  have hgeo := abs_mul_geoKernel_sub_le (b₀ := b₀) (L := L) hC hB hT0 hTB hM_wind
  have hfk_le : fkMassBound C L (B - T) T ≤ (Real.exp (B / (24 * C)) / B) * Real.exp (L / 2) * jtTrumpet C B L := by
    unfold fkMassBound; rw [sub_add_cancel B T]
    have hsh : 2 * Real.sinh (L / 2) ≤ Real.exp (L / 2) := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-(L / 2))]
    have hexp : Real.exp (((B - T) ^ 2 - (B - T) * T + T ^ 2) / (24 * C * B)) ≤ Real.exp (B / (24 * C)) := by
      apply Real.exp_le_exp.mpr
      rw [show B / (24 * C) = B ^ 2 / (24 * C * B) by field_simp [hC.ne', hB.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    calc 2 * Real.sinh (L / 2) / B * jtTrumpet C B L * Real.exp (((B - T) ^ 2 - (B - T) * T + T ^ 2) / (24 * C * B))
        ≤ (Real.exp (L / 2) / B * jtTrumpet C B L) * Real.exp (B / (24 * C)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsh hB.le) hT_nn) hexp (Real.exp_pos _).le (by positivity)
      _ = (Real.exp (B / (24 * C)) / B) * Real.exp (L / 2) * jtTrumpet C B L := by ring
  have htri : |T * H_L - jtTrumpet C B L * D_L / (2 * Real.pi)| ≤
      |D_L| * |T * M_L - jtTrumpet C B L / (2 * Real.pi)| + T * |H_L - D_L * M_L| := by
    have hsp : T * H_L - jtTrumpet C B L * D_L / (2 * Real.pi) =
        D_L * (T * M_L - jtTrumpet C B L / (2 * Real.pi)) + T * (H_L - D_L * M_L) := by ring
    rw [hsp]
    calc |_ + _| ≤ |D_L * (T * M_L - jtTrumpet C B L / (2 * Real.pi))| + |T * (H_L - D_L * M_L)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hT0.le]
  set C1 := T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B)
  set C2 := T * (Real.exp (B / (24 * C)) / B)
  have hw := windingErrorConst_pos (C := C) hb₀ hB
  have hC1_nn : 0 ≤ C1 := mul_nonneg hT0.le (by positivity)
  have hC2_nn : 0 ≤ C2 := mul_nonneg hT0.le (div_nonneg (Real.exp_pos _).le hB.le)
  have hgeo_c : (1 / (2 * Real.pi)) * ((L * T / B) ^ 2 + T / C) + T / (2 * Real.pi * (B - T)) + T * windingErrorConst C b₀ B ≤
      C1 * (1 + L) ^ 2 := by
    have h1sq : (1 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith only [hL0]
    have hL2 : L ^ 2 ≤ (1 + L) ^ 2 := by nlinarith only [hL0]
    have hdiv : T / (2 * Real.pi * (B - T)) ≤ T / (2 * Real.pi * (B / 2)) :=
      div_le_div_of_nonneg_left hT0.le (by positivity) (by nlinarith only [Real.pi_pos, hTB2])
    have hA : (1 / (2 * Real.pi)) * (L * T / B) ^ 2 ≤ T * (1 / (2 * Real.pi * B ^ 2) * T) * (1 + L) ^ 2 := by
      rw [show (1 / (2 * Real.pi)) * (L * T / B) ^ 2 = T * (1 / (2 * Real.pi * B ^ 2) * T) * L ^ 2 by field_simp [Real.pi_pos.ne', hB.ne']]
      exact mul_le_mul_of_nonneg_left hL2 (mul_nonneg hT0.le (mul_nonneg (div_nonneg zero_le_one (by positivity)) hT0.le))
    have hR : (1 / (2 * Real.pi)) * (T / C) + T / (2 * Real.pi * (B - T)) + T * windingErrorConst C b₀ B ≤
        T * (1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B) * (1 + L) ^ 2 := by
      have h1 : (1 / (2 * Real.pi)) * (T / C) + T / (2 * Real.pi * (B / 2)) + T * windingErrorConst C b₀ B =
          T * (1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B) := by
        field_simp [Real.pi_pos.ne', hC.ne', hB.ne']
      have hnnR : 0 ≤ T * (1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B) :=
        mul_nonneg hT0.le (add_nonneg (add_nonneg (div_nonneg zero_le_one (by positivity)) (div_nonneg zero_le_one (by positivity))) hw.le)
      exact (by linarith only [hdiv, h1] : _ ≤ T * (1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B)).trans
        (le_mul_of_one_le_right hnnR h1sq)
    have hC1_sp : C1 * (1 + L) ^ 2 = T * (1 / (2 * Real.pi * B ^ 2) * T) * (1 + L) ^ 2 +
        T * (1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) + windingErrorConst C b₀ B) * (1 + L) ^ 2 := by
      dsimp only [C1]; ring
    linarith only [hA, hR, hC1_sp]
  have hKp_nn : 0 ≤ Keff * pref := mul_nonneg hKeff hpref_nn
  have h1L_nn : 0 ≤ 1 + L := by linarith only [hL0]
  have hP0_nn' : 0 ≤ Keff * (1 + L) ^ 2 * Real.exp (η * L) := mul_nonneg (mul_nonneg hKeff (sq_nonneg _)) (Real.exp_pos _).le
  have hpart1 : |D_L| * |T * M_L - jtTrumpet C B L / (2 * Real.pi)| ≤
      C1 * (Keff * pref * ((1 + L) ^ 4 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))) := by
    have h1a := mul_le_mul (hD_bd.trans hP0_le) (hgeo.trans (mul_le_mul_of_nonneg_left hgeo_c hT_nn)) (abs_nonneg _) hP0_nn'
    have he1 : Real.exp (η * L) * Real.exp (-a_h * L ^ 2) = Real.exp (-a_h * L ^ 2 + η * L) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1b : (Keff * (1 + L) ^ 2 * Real.exp (η * L)) * (jtTrumpet C B L * (C1 * (1 + L) ^ 2)) =
        C1 * (Keff * pref * ((1 + L) ^ 4 * Real.exp (-a_h * L ^ 2 + η * L))) := by
      rw [hT_eq, ← he1]; ring
    rw [h1b] at h1a
    exact h1a.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hL0])) (pow_nonneg h1L_nn 4)) hKp_nn) hC1_nn)
  have hpart2 : T * |H_L - D_L * M_L| ≤
      C2 * (Keff * pref * ((1 + L) ^ 4 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))) := by
    have hfk_nn : 0 ≤ fkMassBound C L (B - T) T := by
      unfold fkMassBound; rw [sub_add_cancel B T]
      exact mul_nonneg (mul_nonneg (div_nonneg (by linarith only [le_sinh_of_nonneg (half_pos hL0).le, hL0]) hB.le) hT_nn) (Real.exp_pos _).le
    have h2a := mul_le_mul_of_nonneg_left (hH_decomp.trans (mul_le_mul hP1_le hfk_le hfk_nn hP0_nn')) hT0.le
    have he2 : Real.exp (η * L) * Real.exp (L / 2) * Real.exp (-a_h * L ^ 2) = Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2b : T * ((Keff * (1 + L) ^ 2 * Real.exp (η * L)) * ((Real.exp (B / (24 * C)) / B) * Real.exp (L / 2) * jtTrumpet C B L)) =
        C2 * (Keff * pref * ((1 + L) ^ 2 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))) := by
      rw [hT_eq, ← he2]; dsimp only [C2]; ring
    rw [h2b] at h2a
    exact h2a.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hL0]) (by norm_num)) (Real.exp_pos _).le) hKp_nn) hC2_nn)
  have hC12 : C1 + C2 = C_T := by dsimp only [C1, C2, C_T]; ring
  have hsum : |T * H_L - jtTrumpet C B L * D_L / (2 * Real.pi)| ≤
      C_T * (Keff * pref * ((1 + L) ^ 4 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))) := by
    calc _ ≤ _ + _ := htri
      _ ≤ _ + _ := add_le_add hpart1 hpart2
      _ = _ := by rw [← add_mul, hC12]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hL0.le]
  calc L * |T * H_L - jtTrumpet C B L * D_L / (2 * Real.pi)|
      ≤ (1 + L) * (C_T * (Keff * pref * ((1 + L) ^ 4 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L)))) :=
        mul_le_mul (by linarith only) hsum (abs_nonneg _) h1L_nn
    _ = C_T * ((Keff * pref) * ((1 + L) ^ 5 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))) := by ring

/-- Full-domain handle short-arc residue `T * g_F^{grav}(B - T, T) → g_Z(B) / (2π)` via the
weighted handle decomposition `H_X = D_X M_geo + E_X` priced by `P₀ + P₁`. -/
theorem mul_realMarkedHandle_right_tendsto {C b₀ B K η : ℝ}
    {D_int P₀ P₁ : ℝ → ℝ} {M_geo H_int : ℝ → ℝ → ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hB : 0 < B) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hP₀_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₀ L) (hP₁_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₁ L)
    (hP_bd : ∀ L ∈ Ioi b₀, P₀ L + P₁ L ≤ K * wpVolume11 L * Real.exp (η * L))
    (hD_meas : AEStronglyMeasurable D_int (volume.restrict (Ioi b₀)))
    (hD_bd : ∀ L ∈ Ioi b₀, |D_int L| ≤ P₀ L)
    (hM_wind : ∀ L ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
      |M_geo L S T - primMarkedKernel C L S T| ≤ windingErrorConst C b₀ B * jtTrumpet C B L)
    (hH_meas : ∀ S T : ℝ, 0 < S → 0 < T → AEStronglyMeasurable (fun L => H_int L S T) (volume.restrict (Ioi b₀)))
    (hH_decomp : ∀ L ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
      |H_int L S T - D_int L * M_geo L S T| ≤ P₁ L * fkMassBound C L S T) :
    Tendsto (fun T : ℝ => T * realMarkedHandle b₀ H_int (B - T) T) (𝓝[>] 0)
      (𝓝 (realUnmarkedHandle C b₀ B D_int / (2 * Real.pi))) := by
  set a_h : ℝ := C / (2 * B)
  have ha_h : 0 < a_h := by dsimp only [a_h]; positivity
  set Keff : ℝ := K * ((1 + 4 * Real.pi ^ 2) / 48)
  have hKeff : 0 ≤ Keff := mul_nonneg hK (by positivity)
  set pref : ℝ := Real.sqrt (C / (2 * Real.pi * B))
  have hpref_nn : 0 ≤ pref := Real.sqrt_nonneg _
  have hdom5 : IntegrableOn (fun L : ℝ => (Keff * pref) * ((1 + L) ^ 5 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))) (Ioi b₀) volume :=
    IntegrableOn.mono_set ((integrableOn_poly5_gaussian ha_h (by linarith)).const_mul (Keff * pref)) (Ioi_subset_Ioi hb₀.le)
  have hD_int : IntegrableOn (fun L : ℝ => L * jtTrumpet C B L * D_int L) (Ioi b₀) volume := by
    refine hdom5.mono' ((continuous_id.aestronglyMeasurable.mul
      (by unfold jtTrumpet; fun_prop : Continuous _).aestronglyMeasurable).mul hD_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    have hL0 : 0 < L := lt_trans hb₀ hL
    have hT_nn : 0 ≤ jtTrumpet C B L := by unfold jtTrumpet; positivity
    have hP_quad : P₀ L + P₁ L ≤ Keff * (1 + L) ^ 2 * Real.exp (η * L) :=
      (hP_bd L hL).trans (by
        simpa [Keff, mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wpVolume11_le_quad hL0.le) hK) (Real.exp_pos _).le)
    have hD_le : |D_int L| ≤ Keff * (1 + L) ^ 2 * Real.exp (η * L) :=
      (hD_bd L hL).trans (le_trans (le_add_of_nonneg_right (hP₁_nn L hL)) hP_quad)
    have hT_eq : jtTrumpet C B L = pref * Real.exp (-a_h * L ^ 2) := by
      unfold jtTrumpet; dsimp only [pref, a_h]; congr 2; ring
    have he1 : Real.exp (-a_h * L ^ 2) * Real.exp (η * L) = Real.exp (-a_h * L ^ 2 + η * L) := by
      rw [← Real.exp_add]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL0.le hT_nn)]
    have h1 := mul_le_mul_of_nonneg_left hD_le (mul_nonneg hL0.le hT_nn)
    rw [hT_eq] at h1 ⊢
    calc L * (pref * Real.exp (-a_h * L ^ 2)) * |D_int L|
        ≤ L * (pref * Real.exp (-a_h * L ^ 2)) * (Keff * (1 + L) ^ 2 * Real.exp (η * L)) := h1
      _ = Keff * pref * (L * (1 + L) ^ 2) * Real.exp (-a_h * L ^ 2 + η * L) := by rw [← he1]; ring
      _ ≤ Keff * pref * (1 + L) ^ 5 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg L, pow_nonneg hL0.le 3]) (mul_nonneg hKeff hpref_nn))
            (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (mul_nonneg (mul_nonneg hKeff hpref_nn) (pow_nonneg (by linarith) 5))
      _ = Keff * pref * ((1 + L) ^ 5 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L)) := by ring
  set M_int : ℝ := ∫ L in Ioi b₀, (Keff * pref) * ((1 + L) ^ 5 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))
  have hC_tend : Tendsto (fun T : ℝ =>
      nuTop * (T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) +
        windingErrorConst C b₀ B + Real.exp (B / (24 * C)) / B) * M_int)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun T : ℝ =>
        nuTop * (T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) +
          windingErrorConst C b₀ B + Real.exp (B / (24 * C)) / B) * M_int)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hC_tend)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hB)] with T hT
  have hT0 : 0 < T := hT.1
  have hTB2 : T < B / 2 := hT.2
  have hS0 : 0 < B - T := by linarith
  set C_T := T * (1 / (2 * Real.pi * B ^ 2) * T + 1 / (2 * Real.pi * C) + 1 / (2 * Real.pi * (B / 2)) +
      windingErrorConst C b₀ B + Real.exp (B / (24 * C)) / B)
  have hpt_err : ∀ L ∈ Ioi b₀,
      ‖L * (T * H_int L (B - T) T - jtTrumpet C B L * D_int L / (2 * Real.pi))‖ ≤
        C_T * ((Keff * pref) * ((1 + L) ^ 5 * Real.exp (-a_h * L ^ 2 + (η + 1 / 2) * L))) := fun L hL =>
    realMarkedHandle_pt_err hC hb₀ hB hK hT0 hTB2 hL (hP₀_nn L hL) (hP₁_nn L hL) (hP_bd L hL) (hD_bd L hL)
      (hM_wind L hL (B - T) T hS0 hT0 (sub_add_cancel B T)) (hH_decomp L hL (B - T) T hS0 hT0 (sub_add_cancel B T))
  have hdiff_int : IntegrableOn (fun L => L * (T * H_int L (B - T) T - jtTrumpet C B L * D_int L / (2 * Real.pi))) (Ioi b₀) volume :=
    (hdom5.const_mul C_T).mono'
      (continuous_id.aestronglyMeasurable.mul
        (((hH_meas (B - T) T hS0 hT0).const_mul T).sub
          (by
            have h1 := ((by unfold jtTrumpet; fun_prop : Continuous fun L : ℝ => jtTrumpet C B L).aestronglyMeasurable.mul hD_meas).mul_const (2 * Real.pi)⁻¹
            simpa only [div_eq_mul_inv] using h1)))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt_err))
  have hH_int : IntegrableOn (fun L => L * (T * H_int L (B - T) T)) (Ioi b₀) volume := by
    have heq : (fun L => L * (T * H_int L (B - T) T)) =
        fun L => L * (T * H_int L (B - T) T - jtTrumpet C B L * D_int L / (2 * Real.pi)) +
          (L * jtTrumpet C B L * D_int L) / (2 * Real.pi) := by ext L; ring
    rw [heq]; exact hdiff_int.add (hD_int.div_const _)
  have hrew_int : T * realMarkedHandle b₀ H_int (B - T) T - realUnmarkedHandle C b₀ B D_int / (2 * Real.pi) =
      nuTop * ∫ L in Ioi b₀, L * (T * H_int L (B - T) T - jtTrumpet C B L * D_int L / (2 * Real.pi)) := by
    unfold realMarkedHandle realUnmarkedHandle
    rw [show T * (nuTop * ∫ L in Ioi b₀, L * H_int L (B - T) T) =
        nuTop * (T * ∫ L in Ioi b₀, L * H_int L (B - T) T) by ring,
      mul_div_assoc, ← mul_sub]; congr 1
    rw [← integral_const_mul, ← integral_div]
    have h1 : ∫ L in Ioi b₀, T * (L * H_int L (B - T) T) = ∫ L in Ioi b₀, L * (T * H_int L (B - T) T) :=
      setIntegral_congr_fun measurableSet_Ioi fun L _ => by ring
    rw [h1, ← integral_sub hH_int (hD_int.div_const _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun L _ => by ring
  rw [norm_norm, hrew_int, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ nuTop by unfold nuTop; norm_num), ← Real.norm_eq_abs]
  have hint_le : ‖∫ L in Ioi b₀, L * (T * H_int L (B - T) T - jtTrumpet C B L * D_int L / (2 * Real.pi))‖ ≤ C_T * M_int :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on hdiff_int.norm (hdom5.const_mul C_T) measurableSet_Ioi hpt_err).trans_eq (integral_const_mul _ _)
  exact mul_le_mul_of_nonneg_left hint_le (show 0 ≤ nuTop by unfold nuTop; norm_num)

/-- Reversed orientation `(T, B - T)` full-domain handle short-arc residue `T * g_F^{grav}(T, B - T) → g_Z(B) / (2π)`. -/
theorem mul_realMarkedHandle_left_tendsto {C b₀ B K η : ℝ}
    {D_int P₀ P₁ : ℝ → ℝ} {M_geo H_int : ℝ → ℝ → ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hB : 0 < B) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hP₀_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₀ L) (hP₁_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₁ L)
    (hP_bd : ∀ L ∈ Ioi b₀, P₀ L + P₁ L ≤ K * wpVolume11 L * Real.exp (η * L))
    (hD_meas : AEStronglyMeasurable D_int (volume.restrict (Ioi b₀)))
    (hD_bd : ∀ L ∈ Ioi b₀, |D_int L| ≤ P₀ L)
    (hM_wind : ∀ L ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
      |M_geo L S T - primMarkedKernel C L S T| ≤ windingErrorConst C b₀ B * jtTrumpet C B L)
    (hH_meas : ∀ S T : ℝ, 0 < S → 0 < T → AEStronglyMeasurable (fun L => H_int L S T) (volume.restrict (Ioi b₀)))
    (hH_decomp : ∀ L ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
      |H_int L S T - D_int L * M_geo L S T| ≤ P₁ L * fkMassBound C L S T) :
    Tendsto (fun T : ℝ => T * realMarkedHandle b₀ H_int T (B - T)) (𝓝[>] 0)
      (𝓝 (realUnmarkedHandle C b₀ B D_int / (2 * Real.pi))) := by
  have hswap := mul_realMarkedHandle_right_tendsto
    (M_geo := fun L S T => M_geo L T S) (H_int := fun L S T => H_int L T S)
    hC hb₀ hB hK hη hP₀_nn hP₁_nn hP_bd hD_meas hD_bd
    (fun L hL S T hS hT hST => by
      rw [primMarkedKernel_symm C L S T]; exact hM_wind L hL T S hT hS (by linarith))
    (fun S T hS hT => hH_meas T S hT hS)
    (fun L hL S T hS hT hST => by
      have hfk : fkMassBound C L T S = fkMassBound C L S T := by unfold fkMassBound; ring_nf
      rw [← hfk]; exact hH_decomp L hL T S hT hS (by linarith))
  exact hswap

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
