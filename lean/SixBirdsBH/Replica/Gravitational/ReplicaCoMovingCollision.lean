/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.ReplicaCoMovingPhysical
import SixBirdsBH.Replica.Gravitational.ReplicaDiracExhaustion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-!
# Co-Moving Short-Arc Base Residue, Canonical Partition, and Bounded Gamma-Feature Mean

Establishes the physical co-moving base and raw-mean short-arc limits on `(0, ∞)` in both
ordered orientations `(B - T, T)` and `(T, B - T)` as `T ↓ 0`: exact `canonZ`, substitution
`r = √(2C/T) y`, `T F₀ → Z_C(B)/(2π)`, `γ`-first bound, `sineTransform_L2_le`, genuine outer
`γ`-integrability of `g_F^{co}`, uniform/length-tail bounds, `g_Z^{co} = 0`, and `T g_F^{co} → 0`.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter Topology Set
open SixBirdsBH.Replica.Gravitational.ReplicaDirac
namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

/-! ### Section 1: Elementary Half-Line Integrals and Exact Canonical Partition `canonZ` -/

private lemma one_le_cosh_col (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, sq_nonneg (Real.exp x - 1),
    show Real.exp x * (Real.exp x + Real.exp (-x) - 2) = (Real.exp x - 1) ^ 2 by linear_combination hmul]

private lemma sinh_nonneg_col {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]

/-- Elementary half-line integral `∫₀^∞ y e^{-y²} dy = 1/2`. -/
theorem integral_Ioi_mul_exp_neg_sq :
    IntegrableOn (fun y : ℝ => y * Real.exp (-y ^ 2)) (Ioi 0) volume ∧
    ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2) = 1 / 2 := by
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(Real.exp (-x ^ 2) / 2)) (y * Real.exp (-y ^ 2)) y := fun y _ => by
    have hp : HasDerivAt (fun x : ℝ => -x ^ 2) (-2 * y) y := by convert (hasDerivAt_pow 2 y).neg using 1; ring
    convert (hp.exp.div_const 2).neg using 1; ring
  have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y * Real.exp (-y ^ 2) := fun y (hy : 0 < y) =>
    mul_nonneg hy.le (Real.exp_pos _).le
  have hlim : Tendsto (fun x : ℝ => -(Real.exp (-x ^ 2) / 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => -x ^ 2) atTop atBot := tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    simpa using ((Real.tendsto_exp_atBot.comp hsq).div_const 2).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim, by rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]; simp⟩

/-- Elementary Gamma-moment integral `∫₀^∞ x² e^{-a x} dx = 2 / a³` for `a > 0`. -/
theorem integral_Ioi_sq_mul_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-a * x)) (Ioi 0) volume ∧
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-a * x) = 2 / a ^ 3 := by
  let F : ℝ → ℝ := fun x => -(x ^ 2 / a + 2 * x / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * x)
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (x ^ 2 * Real.exp (-a * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / a + 2 * t / a ^ 2 + 2 / a ^ 3)) (-(2 * x / a + 2 / a ^ 2)) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2 / a) (2 * x / a) x := by convert (hasDerivAt_pow 2 x).div_const a using 1; ring
      have hl : HasDerivAt (fun t : ℝ => 2 * t / a ^ 2) (2 / a ^ 2) x := by convert ((hasDerivAt_id x).const_mul 2).div_const (a ^ 2) using 1; ring
      exact ((hp.add hl).add_const (2 / a ^ 3)).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
      convert (by simpa using (hasDerivAt_id x).const_mul (-a) : HasDerivAt (fun t : ℝ => -a * t) (-a) x).exp using 1; ring
    convert h1.mul h2 using 1; field_simp [ha.ne']; ring
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x ^ 2 * Real.exp (-a * x) := fun _ _ => by positivity
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (x ^ 2 / a + 2 * x / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * x)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := (6 / a ^ 4 + 12 / a ^ 5 + 12 / a ^ 6)).div_atTop tendsto_id)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hax : 0 ≤ a * x := by positivity
        have hexp : (a * x) ^ 3 / 6 ≤ Real.exp (a * x) := by
          have hsum := Real.sum_le_exp_of_nonneg hax 4; norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; nlinarith [sq_nonneg (a * x)]
        have hinv : Real.exp (-a * x) ≤ ((a * x) ^ 3 / 6)⁻¹ := by
          rw [show -a * x = -(a * x) by ring, Real.exp_neg]; exact inv_anti₀ (by positivity) hexp
        have hx0 : x ≠ 0 := by linarith
        have h1 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ x ^ 2 / a + 2 * x / a ^ 2 + 2 / a ^ 3 by positivity)
        rw [show (x ^ 2 / a + 2 * x / a ^ 2 + 2 / a ^ 3) * ((a * x) ^ 3 / 6)⁻¹ = (6 / a ^ 4) / x + (12 / a ^ 5) / x ^ 2 + (12 / a ^ 6) / x ^ 3 by field_simp [ha.ne', hx0]; ring] at h1
        have h2' := div_le_div_of_nonneg_left (show 0 ≤ 12 / a ^ 5 by positivity) (by linarith : 0 < x) (by nlinarith : x ≤ x ^ 2)
        have h3' := div_le_div_of_nonneg_left (show 0 ≤ 12 / a ^ 6 by positivity) (by linarith : 0 < x) (by nlinarith : x ≤ x ^ 3)
        dsimp only [id]; linarith [show (6 / a ^ 4 + 12 / a ^ 5 + 12 / a ^ 6) / x = (6 / a ^ 4) / x + (12 / a ^ 5) / x + (12 / a ^ 6) / x by ring]
    have hneg : Tendsto (fun x : ℝ => -((x ^ 2 / a + 2 * x / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * x))) atTop (𝓝 0) := by simpa using h1.neg
    exact hneg.congr fun x => by dsimp only [F]; ring
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim, by rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]; dsimp only [F]; simp⟩

/-- Exact canonical JT disk partition `Z_C(B) = ∫₀^∞ ρ(s) e^{-B s²/(2C)} ds`. -/
def canonZ (C B : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), diracRhoS s * Real.exp (-B * diracEnergyS C s)

theorem integrableOn_diracRhoS_exp {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    IntegrableOn (fun s : ℝ => diracRhoS s * Real.exp (-B * diracEnergyS C s)) (Ioi 0) volume := by
  have ha : 0 < B / (2 * C) := by positivity
  refine ((integrableOn_cubicGaussian_Ioi ha (show 0 ≤ 2 * Real.pi by positivity)).const_mul (1 / Real.pi ^ 2)).mono'
    (by unfold diracRhoS diracEnergyS; fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (mul_nonneg (diracRhoS_nonneg hs.le) (Real.exp_pos _).le)]; unfold diracRhoS diracEnergyS
  have hsinh : Real.sinh (2 * Real.pi * s) ≤ Real.exp (2 * Real.pi * s) := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-(2 * Real.pi * s)), Real.exp_pos (2 * Real.pi * s)]
  have h1 : s * Real.sinh (2 * Real.pi * s) ≤ (1 + s) ^ 3 * Real.exp (2 * Real.pi * s) := mul_le_mul (by nlinarith [sq_nonneg s]) hsinh (sinh_nonneg_col (by positivity)) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (sq_nonneg Real.pi)) (Real.exp_pos (-(B / (2 * C)) * s ^ 2)).le
  rw [show -B * (s ^ 2 / (2 * C)) = -(B / (2 * C)) * s ^ 2 by ring]
  refine h2.trans_eq ?_; rw [show -(B / (2 * C)) * s ^ 2 + 2 * Real.pi * s = 2 * Real.pi * s + (-(B / (2 * C)) * s ^ 2) by ring, Real.exp_add]; ring

/-- Exact closed canonical partition formula `Z_C(B) = √(2 C³ / (π B³)) exp(2 π² C / B) > 0`. -/
theorem canonZ_eq_exact {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    canonZ C B = Real.sqrt (2 * C ^ 3 / (Real.pi * B ^ 3)) * Real.exp (2 * Real.pi ^ 2 * C / B) := by
  set a : ℝ := B / (2 * C)
  have ha : 0 < a := by positivity
  have hrew : ∀ s : ℝ, diracRhoS s * Real.exp (-B * diracEnergyS C s) =
      (1 / Real.pi ^ 2) * (s * Real.sinh (2 * Real.pi * s) * Real.exp (-a * s ^ 2)) := fun s => by
    unfold diracRhoS diracEnergyS; dsimp only [a]; field_simp [hC.ne', Real.pi_pos.ne']
  have hcomp_eq : ∀ c s : ℝ, s * Real.exp (-a * s ^ 2 + c * s) =
      Real.exp (c ^ 2 / (4 * a)) * ((s - c / (2 * a)) * Real.exp (-a * (s - c / (2 * a)) ^ 2) +
        (c / (2 * a)) * Real.exp (-a * (s - c / (2 * a)) ^ 2)) := fun c s => by
    rw [show -a * s ^ 2 + c * s = c ^ 2 / (4 * a) + (-a * (s - c / (2 * a)) ^ 2) by field_simp [ha.ne']; ring, Real.exp_add]; ring
  have hg1 : Integrable (fun u : ℝ => u * Real.exp (-a * u ^ 2)) volume := by
    simpa [Real.rpow_one] using integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 1)
  have hg0 : Integrable (fun u : ℝ => Real.exp (-a * u ^ 2)) volume := integrable_exp_neg_mul_sq ha
  have hshift_int : ∀ c : ℝ, Integrable (fun s : ℝ => s * Real.exp (-a * s ^ 2 + c * s)) volume := fun c => by
    simp_rw [hcomp_eq c]; exact ((hg1.comp_sub_right (c / (2 * a))).add ((hg0.comp_sub_right (c / (2 * a))).const_mul _)).const_mul _
  have hshift_val : ∀ c : ℝ, ∫ s : ℝ, s * Real.exp (-a * s ^ 2 + c * s) =
      (c / (2 * a)) * Real.sqrt (Real.pi / a) * Real.exp (c ^ 2 / (4 * a)) := fun c => by
    simp_rw [hcomp_eq c, integral_const_mul]
    rw [integral_add (hg1.comp_sub_right _) ((hg0.comp_sub_right _).const_mul _),
      integral_sub_right_eq_self (fun u : ℝ => u * Real.exp (-a * u ^ 2)),
      integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-a * u ^ 2))]
    have hodd : ∫ u : ℝ, u * Real.exp (-a * u ^ 2) = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self (fun u : ℝ => u * Real.exp (-a * u ^ 2)) (volume : Measure ℝ)
      rw [show (fun u : ℝ => (-u) * Real.exp (-a * (-u) ^ 2)) = fun u => -(u * Real.exp (-a * u ^ 2)) by ext u; simp, integral_neg] at hneg; linarith
    rw [hodd, zero_add, integral_gaussian a]; ring
  have hsplit : (fun s : ℝ => s * Real.sinh (2 * Real.pi * s) * Real.exp (-a * s ^ 2)) =
      fun s => (1 / 2) * (s * Real.exp (-a * s ^ 2 + (2 * Real.pi) * s) - s * Real.exp (-a * s ^ 2 + (-(2 * Real.pi)) * s)) := by
    ext s; rw [Real.sinh_eq]
    linear_combination (s / 2) * (by rw [← Real.exp_add]; congr 1; ring : Real.exp (2 * Real.pi * s) * Real.exp (-a * s ^ 2) = Real.exp (-a * s ^ 2 + 2 * Real.pi * s)) -
      (s / 2) * (by rw [← Real.exp_add]; congr 1; ring : Real.exp (-(2 * Real.pi * s)) * Real.exp (-a * s ^ 2) = Real.exp (-a * s ^ 2 + -(2 * Real.pi) * s))
  have hint_all : Integrable (fun s : ℝ => s * Real.sinh (2 * Real.pi * s) * Real.exp (-a * s ^ 2)) volume := by
    rw [hsplit]; exact ((hshift_int _).sub (hshift_int _)).const_mul _
  have hIoi_eq : ∫ s in Ioi (0 : ℝ), s * Real.sinh (2 * Real.pi * s) * Real.exp (-a * s ^ 2) =
      (1 / 2) * ∫ s : ℝ, s * Real.sinh (2 * Real.pi * s) * Real.exp (-a * s ^ 2) := by
    have hneg_eq : ∫ s in (Ioi (0 : ℝ))ᶜ, s * Real.sinh (2 * Real.pi * s) * Real.exp (-a * s ^ 2) =
        ∫ s in Ioi (0 : ℝ), s * Real.sinh (2 * Real.pi * s) * Real.exp (-a * s ^ 2) := by
      rw [compl_Ioi, MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_neg_eq_self _ (volume : Measure ℝ)]
      congr 1; ext s; by_cases hs : 0 < s
      · simp [Set.indicator, hs, show -s < 0 by linarith]
      · simp [Set.indicator, hs, show ¬ -s < 0 by linarith]
    linarith [integral_add_compl (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi hint_all, hneg_eq]
  have hfull : ∫ s : ℝ, s * Real.sinh (2 * Real.pi * s) * Real.exp (-a * s ^ 2) =
      (Real.pi / a) * Real.sqrt (Real.pi / a) * Real.exp (Real.pi ^ 2 / a) := by
    rw [hsplit, integral_const_mul, integral_sub (hshift_int _) (hshift_int _), hshift_val, hshift_val,
      show (-(2 * Real.pi)) ^ 2 / (4 * a) = Real.pi ^ 2 / a by ring, show (2 * Real.pi) ^ 2 / (4 * a) = Real.pi ^ 2 / a by ring]; ring
  unfold canonZ; simp_rw [hrew, integral_const_mul]; rw [hIoi_eq, hfull,
    show Real.pi ^ 2 / a = 2 * Real.pi ^ 2 * C / B by dsimp only [a]; field_simp [hC.ne', hB.ne'],
    show 1 / Real.pi ^ 2 * (1 / 2 * (Real.pi / a * Real.sqrt (Real.pi / a) * Real.exp (2 * Real.pi ^ 2 * C / B))) =
      (1 / Real.pi ^ 2 * (1 / 2 * (Real.pi / a * Real.sqrt (Real.pi / a)))) * Real.exp (2 * Real.pi ^ 2 * C / B) by ring]
  congr 1
  have h1 : 1 / Real.pi ^ 2 * (1 / 2 * (Real.pi / a * Real.sqrt (Real.pi / a))) = (C / (Real.pi * B)) * Real.sqrt (2 * Real.pi * C / B) := by
    dsimp only [a]; rw [show Real.pi / (B / (2 * C)) = 2 * Real.pi * C / B by field_simp [hC.ne', hB.ne']]; field_simp [hC.ne', hB.ne', Real.pi_pos.ne']
  rw [h1, ← Real.sqrt_sq (show 0 ≤ C / (Real.pi * B) * Real.sqrt (2 * Real.pi * C / B) by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  congr 1; field_simp [hC.ne', hB.ne', Real.pi_pos.ne']

theorem canonZ_pos {C B : ℝ} (hC : 0 < C) (hB : 0 < B) : 0 < canonZ C B := by rw [canonZ_eq_exact hC hB]; positivity

/-! ### Section 2: Base Two-Point Short-Arc Residue (Both Ordered Orientations) -/

/-- Bare Dirac two-point kernel in `s`-coordinates `k_C(E_s, E_r)`. -/
def diracBareKernelS (C s r : ℝ) : ℝ :=
  Real.pi / (2 * C * (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * r)))

/-- Bare thermal partner row `Q_T(s) = ∫₀^∞ ρ(r) k_C(E_s, E_r) e^{-T E_r} dr`. -/
def diracPartnerQ (C T s : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r)

/-- Base disk two-point function `F₀(S, T) = ∫₀^∞ ρ(s) e^{-S E_s} Q_T(s) ds`. -/
def diracBaseF0 (C S T : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), diracRhoS s * Real.exp (-S * diracEnergyS C s) * diracPartnerQ C T s

lemma diracBareKernelS_symm (C s r : ℝ) : diracBareKernelS C s r = diracBareKernelS C r s := by unfold diracBareKernelS; ring
lemma diracBareKernelS_pos {C : ℝ} (hC : 0 < C) (s r : ℝ) : 0 < diracBareKernelS C s r :=
  div_pos Real.pi_pos (mul_pos (by positivity) (add_pos (Real.cosh_pos _) (Real.cosh_pos _)))
lemma diracBareKernelS_le {C : ℝ} (hC : 0 < C) (s r : ℝ) : diracBareKernelS C s r ≤ Real.pi / (4 * C) :=
  div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith [one_le_cosh_col (2 * Real.pi * s), one_le_cosh_col (2 * Real.pi * r)])

/-- Exact substitution `r = √(2C/T) y` for `T * Q_T(s)`. -/
theorem mul_diracPartnerQ_eq_subst {C T : ℝ} (hC : 0 < C) (hT : 0 < T) (s : ℝ) :
    T * diracPartnerQ C T s =
      (1 / Real.pi) * ∫ y in Ioi (0 : ℝ),
        y * (Real.sinh (2 * Real.pi * Real.sqrt (2 * C / T) * y) /
          (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * Real.sqrt (2 * C / T) * y))) *
        Real.exp (-y ^ 2) := by
  set α : ℝ := Real.sqrt (2 * C / T)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα2 : α ^ 2 = 2 * C / T := Real.sq_sqrt (by positivity)
  unfold diracPartnerQ
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun r : ℝ => diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r)) 0 hα
  rw [mul_zero, smul_eq_mul] at hsub
  have hmul_eq : T * ∫ r in Ioi (0 : ℝ), diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r) =
      ∫ y in Ioi (0 : ℝ), α * (T * (diracRhoS (α * y) * diracBareKernelS C s (α * y) * Real.exp (-T * diracEnergyS C (α * y)))) := by
    rw [integral_const_mul, integral_const_mul, hsub]; field_simp [hα.ne']
  rw [hmul_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  unfold diracRhoS diracBareKernelS diracEnergyS
  have hexp : -T * ((α * y) ^ 2 / (2 * C)) = -y ^ 2 := by rw [mul_pow, hα2]; field_simp [hC.ne', hT.ne']
  rw [hexp, show 2 * Real.pi * (α * y) = 2 * Real.pi * α * y by ring]
  have hden : Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y) ≠ 0 := ne_of_gt (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
  have hα_mul : α * α = 2 * C / T := by rw [← sq, hα2]
  rw [show α * (T * (α * y * Real.sinh (2 * Real.pi * α * y) / Real.pi ^ 2 *
          (Real.pi / (2 * C * (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y)))) * Real.exp (-y ^ 2))) =
      (α * α) * T / (2 * C) * (1 / Real.pi * (y * (Real.sinh (2 * Real.pi * α * y) /
          (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y))) * Real.exp (-y ^ 2))) by
    field_simp [hC.ne', hT.ne', Real.pi_pos.ne', hden], hα_mul]; field_simp [hC.ne', hT.ne']

private lemma partnerIntegrand_pt {α s y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    0 ≤ y * (Real.sinh (2 * Real.pi * α * y) / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y))) * Real.exp (-y ^ 2) ∧
    y * (Real.sinh (2 * Real.pi * α * y) / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y))) * Real.exp (-y ^ 2) ≤ y * Real.exp (-y ^ 2) := by
  have hsh_nn : 0 ≤ Real.sinh (2 * Real.pi * α * y) := sinh_nonneg_col (by positivity)
  have hden_pos : 0 < Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y) := add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hsc : Real.sinh (2 * Real.pi * α * y) ≤ Real.cosh (2 * Real.pi * α * y) := by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(2 * Real.pi * α * y))]
  have hq : Real.sinh (2 * Real.pi * α * y) / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y)) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith [Real.cosh_pos (2 * Real.pi * s)])
  refine ⟨mul_nonneg (mul_nonneg hy.le (div_nonneg hsh_nn hden_pos.le)) (Real.exp_pos _).le, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hq hy.le; rw [mul_one] at h1; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma continuous_partnerIntegrand (α s : ℝ) :
    Continuous (fun y : ℝ => y * (Real.sinh (2 * Real.pi * α * y) / (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y))) * Real.exp (-y ^ 2)) :=
  (continuous_id.mul ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
    (continuous_const.add (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
    fun _ => ne_of_gt (add_pos (Real.cosh_pos _) (Real.cosh_pos _)))).mul (by fun_prop)

/-- Uniform bound `0 ≤ T * Q_T(s) ≤ 1/(2π)` for all `C, T > 0` and all `s : ℝ`. -/
theorem mul_diracPartnerQ_bounds {C T : ℝ} (hC : 0 < C) (hT : 0 < T) (s : ℝ) :
    0 ≤ T * diracPartnerQ C T s ∧ T * diracPartnerQ C T s ≤ 1 / (2 * Real.pi) := by
  rw [mul_diracPartnerQ_eq_subst hC hT s]
  set α : ℝ := Real.sqrt (2 * C / T); have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hint : IntegrableOn (fun y : ℝ => y * (Real.sinh (2 * Real.pi * α * y) /
      (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * α * y))) * Real.exp (-y ^ 2)) (Ioi 0) volume :=
    integral_Ioi_mul_exp_neg_sq.1.mono' (continuous_partnerIntegrand α s).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => by rw [Real.norm_of_nonneg (partnerIntegrand_pt hα hy).1]; exact (partnerIntegrand_pt hα hy).2))
  refine ⟨mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun y hy => (partnerIntegrand_pt hα hy).1), ?_⟩
  have hmono := setIntegral_mono_on hint integral_Ioi_mul_exp_neg_sq.1 measurableSet_Ioi fun y hy => (partnerIntegrand_pt hα hy).2
  rw [integral_Ioi_mul_exp_neg_sq.2] at hmono
  calc (1 / Real.pi) * ∫ y in Ioi (0 : ℝ), _ ≤ (1 / Real.pi) * (1 / 2) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 1 / (2 * Real.pi) := by ring

/-- Pointwise short-arc limit `T * Q_T(s) → 1/(2π)` as `T ↓ 0`. -/
theorem mul_diracPartnerQ_tendsto {C : ℝ} (hC : 0 < C) (s : ℝ) :
    Tendsto (fun T : ℝ => T * diracPartnerQ C T s) (𝓝[>] 0) (𝓝 (1 / (2 * Real.pi))) := by
  let F : ℝ → ℝ → ℝ := fun T y =>
    y * (Real.sinh (2 * Real.pi * Real.sqrt (2 * C / T) * y) /
      (Real.cosh (2 * Real.pi * s) + Real.cosh (2 * Real.pi * Real.sqrt (2 * C / T) * y))) * Real.exp (-y ^ 2)
  have hlim_int : Tendsto (fun T : ℝ => ∫ y in Ioi (0 : ℝ), F T y) (𝓝[>] 0) (𝓝 (∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y => y * Real.exp (-y ^ 2))
      (eventually_nhdsWithin_of_forall fun T _ => (continuous_partnerIntegrand (Real.sqrt (2 * C / T)) s).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun T (hT : 0 < T) => by
        have hα : 0 < Real.sqrt (2 * C / T) := Real.sqrt_pos.mpr (by positivity)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        dsimp only [F]; rw [Real.norm_of_nonneg (partnerIntegrand_pt hα hy).1]; exact (partnerIntegrand_pt hα hy).2)
      integral_Ioi_mul_exp_neg_sq.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hA : Tendsto (fun T : ℝ => 2 * Real.pi * Real.sqrt (2 * C / T) * y) (𝓝[>] 0) atTop := by
      have hdiv : Tendsto (fun T : ℝ => 2 * C / T) (𝓝[>] 0) atTop := Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
      have hsq : Tendsto (fun T : ℝ => Real.sqrt (2 * C / T)) (𝓝[>] 0) atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hdiv).congr fun T => (Real.sqrt_eq_rpow _).symm
      simpa [mul_assoc, mul_comm, mul_left_comm] using (Tendsto.const_mul_atTop (show 0 < 2 * Real.pi * y by positivity) hsq)
    have hrat : Tendsto (fun A : ℝ => Real.sinh A / (Real.cosh (2 * Real.pi * s) + Real.cosh A)) atTop (𝓝 1) := by
      have he1 : Tendsto (fun A : ℝ => Real.exp (-A)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have he2 : Tendsto (fun A : ℝ => Real.exp (-2 * A)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      have hden0 : Tendsto (fun A : ℝ => 2 * Real.cosh (2 * Real.pi * s) * Real.exp (-A)) atTop (𝓝 0) := by simpa using he1.const_mul (2 * Real.cosh (2 * Real.pi * s))
      have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).sub he2).div ((hden0.add (tendsto_const_nhds (x := (1 : ℝ)))).add he2) (by norm_num)
      simp only [sub_zero, zero_add, add_zero, div_one] at hdiv
      refine hdiv.congr' (Eventually.of_forall fun A => ?_)
      dsimp only [Pi.div_apply]; rw [Real.sinh_eq A, Real.cosh_eq A]
      have hm1 : Real.exp A * Real.exp (-A) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-2 * A) = Real.exp (-A) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hcs := Real.cosh_pos (2 * Real.pi * s); rw [div_eq_div_iff (by positivity) (by positivity), h2]
      linear_combination -(Real.cosh (2 * Real.pi * s) + Real.exp (-A)) * hm1
    simpa [F, mul_one] using ((tendsto_const_nhds (x := y)).mul (hrat.comp hA)).mul (tendsto_const_nhds (x := Real.exp (-y ^ 2)))
  have hfin := hlim_int.const_mul (1 / Real.pi)
  rw [integral_Ioi_mul_exp_neg_sq.2, show (1 / Real.pi) * (1 / 2) = 1 / (2 * Real.pi) by ring] at hfin
  exact hfin.congr' (eventually_nhdsWithin_of_forall fun T hT => (mul_diracPartnerQ_eq_subst hC hT s).symm)

/-- Symmetry `F₀(S, T) = F₀(T, S)` via Tonelli/Fubini on `(0, ∞) × (0, ∞)`. -/
theorem diracBaseF0_symm {C S T : ℝ} (hC : 0 < C) (hS : 0 < S) (hT : 0 < T) :
    diracBaseF0 C S T = diracBaseF0 C T S := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ → ℝ → ℝ := fun s r =>
    diracRhoS s * Real.exp (-S * diracEnergyS C s) * (diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r))
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    let B : ℝ × ℝ → ℝ := fun p =>
      (Real.pi / (4 * C)) * ((diracRhoS p.1 * Real.exp (-S * diracEnergyS C p.1)) * (diracRhoS p.2 * Real.exp (-T * diracEnergyS C p.2)))
    have hB : Integrable B (μ.prod μ) :=
      ((integrableOn_diracRhoS_exp hC hS).mul_prod (integrableOn_diracRhoS_exp hC hT)).const_mul _
    have hc : Continuous (Function.uncurry G) := by
      unfold Function.uncurry G diracRhoS diracEnergyS diracBareKernelS
      have hden : ∀ p : ℝ × ℝ, 2 * C * (Real.cosh (2 * Real.pi * p.1) + Real.cosh (2 * Real.pi * p.2)) ≠ 0 :=
        fun p => ne_of_gt (mul_pos (by positivity) (add_pos (Real.cosh_pos _) (Real.cosh_pos _)))
      have hk : Continuous (fun p : ℝ × ℝ => Real.pi / (2 * C * (Real.cosh (2 * Real.pi * p.1) + Real.cosh (2 * Real.pi * p.2)))) :=
        continuous_const.div (continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_fst)).add
          (Real.continuous_cosh.comp (continuous_const.mul continuous_snd)))) hden
      exact (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1 * Real.sinh (2 * Real.pi * p.1) / Real.pi ^ 2 * Real.exp (-S * (p.1 ^ 2 / (2 * C))))).mul
        (((by fun_prop : Continuous (fun p : ℝ × ℝ => p.2 * Real.sinh (2 * Real.pi * p.2) / Real.pi ^ 2)).mul hk).mul
          (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.exp (-T * (p.2 ^ 2 / (2 * C))))))
    refine hB.mono' hc.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      dsimp only [μ]; rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with p hp
    dsimp only [Function.uncurry, G, B]
    have hρ1 := diracRhoS_nonneg hp.1.le; have hρ2 := diracRhoS_nonneg hp.2.le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hρ1 (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg hρ2 (diracBareKernelS_pos hC p.1 p.2).le) (Real.exp_pos _).le))]
    rw [show diracRhoS p.1 * Real.exp (-S * diracEnergyS C p.1) * (diracRhoS p.2 * diracBareKernelS C p.1 p.2 * Real.exp (-T * diracEnergyS C p.2)) =
        diracBareKernelS C p.1 p.2 * ((diracRhoS p.1 * Real.exp (-S * diracEnergyS C p.1)) * (diracRhoS p.2 * Real.exp (-T * diracEnergyS C p.2))) by ring]
    exact mul_le_mul_of_nonneg_right (diracBareKernelS_le hC p.1 p.2) (by positivity)
  unfold diracBaseF0 diracPartnerQ
  have h1 : ∀ s, diracRhoS s * Real.exp (-S * diracEnergyS C s) *
      (∫ r in Ioi (0 : ℝ), diracRhoS r * diracBareKernelS C s r * Real.exp (-T * diracEnergyS C r)) = ∫ r in Ioi (0 : ℝ), G s r :=
    fun s => (integral_const_mul _ _).symm
  simp_rw [h1]; rw [integral_integral_swap hG_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by dsimp only [G]; rw [diracBareKernelS_symm C s r]; ring

/-- Base short-arc residue `T * F₀(B - T, T) → Z_C(B) / (2π)` and `T * F₀(T, B - T) → Z_C(B) / (2π)`. -/
theorem mul_diracBaseF0_right_tendsto {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    Tendsto (fun T : ℝ => T * diracBaseF0 C (B - T) T) (𝓝[>] 0) (𝓝 (canonZ C B / (2 * Real.pi))) := by
  let F : ℝ → ℝ → ℝ := fun T s => diracRhoS s * Real.exp (-(B - T) * diracEnergyS C s) * (T * diracPartnerQ C T s)
  have hlim : Tendsto (fun T : ℝ => ∫ s in Ioi (0 : ℝ), F T s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), diracRhoS s * Real.exp (-B * diracEnergyS C s) * (1 / (2 * Real.pi)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s => (1 / (2 * Real.pi)) * (diracRhoS s * Real.exp (-(B / 2) * diracEnergyS C s))) ?_ ?_
      ((integrableOn_diracRhoS_exp hC (half_pos hB)).const_mul _) ?_
    · refine eventually_nhdsWithin_of_forall fun T (hT : 0 < T) => ?_
      have hQ_cont : Continuous (diracPartnerQ C T) := by
        refine continuous_of_dominated (μ := volume.restrict (Ioi 0))
          (bound := fun r => (Real.pi / (4 * C)) * (diracRhoS r * Real.exp (-T * diracEnergyS C r)))
          (fun s => (((by unfold diracRhoS; fun_prop : Continuous diracRhoS).mul
            (continuous_const.div (continuous_const.mul (continuous_const.add (Real.continuous_cosh.comp (continuous_const.mul continuous_id))))
              fun r => ne_of_gt (mul_pos (by positivity) (add_pos (Real.cosh_pos _) (Real.cosh_pos _))))).mul
            (by unfold diracEnergyS; fun_prop)).aestronglyMeasurable)
          (fun s => by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
                       rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRhoS_nonneg hr.le) (diracBareKernelS_pos hC s r).le) (Real.exp_pos _).le)]
                       linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (diracBareKernelS_le hC s r) (diracRhoS_nonneg hr.le)) (Real.exp_pos (-T * diracEnergyS C r)).le])
          ((integrableOn_diracRhoS_exp hC hT).const_mul _)
          (Eventually.of_forall fun r => (continuous_const.mul (continuous_const.div (continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const))
            fun s => ne_of_gt (mul_pos (by positivity) (add_pos (Real.cosh_pos _) (Real.cosh_pos _))))).mul continuous_const)
      exact ((by unfold diracRhoS diracEnergyS; fun_prop : Continuous fun s : ℝ => diracRhoS s * Real.exp (-(B - T) * diracEnergyS C s)).mul
        (continuous_const.mul hQ_cont)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hB)] with T hT
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hQ := mul_diracPartnerQ_bounds hC hT.1 s
      have hEs : 0 ≤ diracEnergyS C s := by unfold diracEnergyS; positivity
      have hexp : Real.exp (-(B - T) * diracEnergyS C s) ≤ Real.exp (-(B / 2) * diracEnergyS C s) :=
        Real.exp_le_exp.mpr (by nlinarith [hT.2])
      dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (diracRhoS_nonneg hs.le) (Real.exp_pos _).le) hQ.1)]
      calc diracRhoS s * Real.exp (-(B - T) * diracEnergyS C s) * (T * diracPartnerQ C T s)
          ≤ diracRhoS s * Real.exp (-(B / 2) * diracEnergyS C s) * (1 / (2 * Real.pi)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp (diracRhoS_nonneg hs.le)) hQ.2 hQ.1 (mul_nonneg (diracRhoS_nonneg hs.le) (Real.exp_pos _).le)
        _ = (1 / (2 * Real.pi)) * (diracRhoS s * Real.exp (-(B / 2) * diracEnergyS C s)) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hc : Continuous (fun T : ℝ => diracRhoS s * Real.exp (-(B - T) * diracEnergyS C s)) := by fun_prop
      have h1 : Tendsto (fun T : ℝ => diracRhoS s * Real.exp (-(B - T) * diracEnergyS C s)) (𝓝[>] 0)
          (𝓝 (diracRhoS s * Real.exp (-B * diracEnergyS C s))) := by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact h1.mul (mul_diracPartnerQ_tendsto hC s)
  rw [integral_mul_const] at hlim
  have hlim' : Tendsto (fun T : ℝ => ∫ s in Ioi (0 : ℝ), F T s) (𝓝[>] 0) (𝓝 (canonZ C B / (2 * Real.pi))) := by
    convert hlim using 2; unfold canonZ; ring
  refine hlim'.congr' (Eventually.of_forall fun T => ?_)
  dsimp only; unfold diracBaseF0; rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by dsimp only [F]; ring

theorem mul_diracBaseF0_left_tendsto {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    Tendsto (fun T : ℝ => T * diracBaseF0 C T (B - T)) (𝓝[>] 0) (𝓝 (canonZ C B / (2 * Real.pi))) :=
  (mul_diracBaseF0_right_tendsto hC hB).congr' <| by
    filter_upwards [Ioo_mem_nhdsGT hB] with T hT
    rw [diracBaseF0_symm hC (by linarith [hT.2]) hT.1]

/-! ### Section 3: Gamma-Feature `γ`-First Bound, Finite-Sine Bessel Passage & `T g_F^{co} → 0` -/

/-- Derivative of the rank-one Laplace/Gamma feature `g'_{γ,p}(s) = -(γ X'_s + p E'_s) exp(-γ X_s - p E_s)`. -/
def gammaFeatureDeriv (C γ p s : ℝ) : ℝ :=
  -(γ * (2 * Real.pi * Real.sinh (2 * Real.pi * s)) + p * (s / C)) *
    Real.exp (-γ * Real.cosh (2 * Real.pi * s) - p * diracEnergyS C s)

/-- Explicit finite exponential majorant constant `Q_exp(C, B_max) = 2π + B_max² / (2 π³ C²)`. -/
def gammaMajorantConst (C B_max : ℝ) : ℝ := 2 * Real.pi + B_max ^ 2 / (2 * Real.pi ^ 3 * C ^ 2)
lemma gammaMajorantConst_nonneg {C B_max : ℝ} (hC : 0 < C) : 0 ≤ gammaMajorantConst C B_max := by unfold gammaMajorantConst; positivity

private lemma abs_gammaFeatureDeriv_le {C γ p s : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hp : 0 ≤ p) (hs : 0 < s) :
    |gammaFeatureDeriv C γ p s| ≤ ((γ * 2 * Real.pi + p / (2 * Real.pi * C)) * (8 / γ ^ 2)) * Real.exp (-(2 * Real.pi) * s) := by
  have hexp_dom : ∀ u : ℝ, 0 < u → Real.exp (-(γ / 2) * Real.exp u) ≤ (8 / γ ^ 2) * Real.exp (-2 * u) := fun u _ => by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (γ / 2) * Real.exp u by positivity) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hlb : ((γ / 2) * Real.exp u) ^ 2 / 2 ≤ Real.exp ((γ / 2) * Real.exp u) := by nlinarith [Real.exp_pos u]
    rw [show -(γ / 2) * Real.exp u = -((γ / 2) * Real.exp u) by ring, Real.exp_neg]
    calc (Real.exp ((γ / 2) * Real.exp u))⁻¹ ≤ (((γ / 2) * Real.exp u) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hlb
      _ = (8 / γ ^ 2) * Real.exp (-2 * u) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast
          rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]; field_simp [hγ.ne', (Real.exp_pos (2 * u)).ne']; ring
  unfold gammaFeatureDeriv
  have hsh_nn : 0 ≤ Real.sinh (2 * Real.pi * s) := sinh_nonneg_col (by positivity)
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (Real.exp_pos _).le]
  have hsh : Real.sinh (2 * Real.pi * s) ≤ Real.exp (2 * Real.pi * s) := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-(2 * Real.pi * s)), Real.exp_pos (2 * Real.pi * s)]
  have hch : Real.exp (2 * Real.pi * s) / 2 ≤ Real.cosh (2 * Real.pi * s) := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * Real.pi * s))]
  have he : Real.exp (-γ * Real.cosh (2 * Real.pi * s) - p * diracEnergyS C s) ≤ Real.exp (-(γ / 2) * Real.exp (2 * Real.pi * s)) :=
    Real.exp_le_exp.mpr (by have hpE : 0 ≤ p * diracEnergyS C s := (by unfold diracEnergyS; positivity); nlinarith)
  have hs_le : s ≤ (1 / (2 * Real.pi)) * Real.exp (2 * Real.pi * s) := by
    have h2 : 2 * Real.pi * s ≤ Real.exp (2 * Real.pi * s) := by linarith [Real.add_one_le_exp (2 * Real.pi * s)]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    rwa [show 1 / (2 * Real.pi) * (2 * Real.pi * s) = s by field_simp [Real.pi_pos.ne']] at h3
  have hlin : γ * (2 * Real.pi * Real.sinh (2 * Real.pi * s)) + p * (s / C) ≤
      (γ * 2 * Real.pi + p / (2 * Real.pi * C)) * Real.exp (2 * Real.pi * s) := by
    have h1 := mul_le_mul_of_nonneg_left hsh (show 0 ≤ γ * (2 * Real.pi) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs_le hC.le) hp
    rw [show p * ((1 / (2 * Real.pi)) * Real.exp (2 * Real.pi * s) / C) = (p / (2 * Real.pi * C)) * Real.exp (2 * Real.pi * s) by field_simp [hC.ne', Real.pi_pos.ne']] at h2
    linarith
  calc (γ * (2 * Real.pi * Real.sinh (2 * Real.pi * s)) + p * (s / C)) * Real.exp (-γ * Real.cosh (2 * Real.pi * s) - p * diracEnergyS C s)
      ≤ ((γ * 2 * Real.pi + p / (2 * Real.pi * C)) * Real.exp (2 * Real.pi * s)) * ((8 / γ ^ 2) * Real.exp (-2 * (2 * Real.pi * s))) :=
        mul_le_mul hlin (he.trans (hexp_dom (2 * Real.pi * s) (by positivity))) (Real.exp_pos _).le (by positivity)
    _ = ((γ * 2 * Real.pi + p / (2 * Real.pi * C)) * (8 / γ ^ 2)) * (Real.exp (2 * Real.pi * s) * Real.exp (-2 * (2 * Real.pi * s))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Exact `γ`-first integration bound `∫₀^∞ ‖g'_{γ,p}‖₂² dγ ≤ ∫₀^∞ (2π² + B_max² s²/C²) sech(2π s) ds ≤ Q_exp`. -/
theorem gammaFeature_gammaFirst_bound {C B_max p : ℝ} (hC : 0 < C) (hp0 : 0 ≤ p) (hpB : p ≤ B_max) :
    IntegrableOn (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 p q.2) ^ 2) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume ∧
    (∀ γ ∈ Ioi (0 : ℝ), IntegrableOn (fun s : ℝ => (gammaFeatureDeriv C γ p s) ^ 2) (Ioi 0) volume) ∧
    (∀ γ ∈ Ioi (0 : ℝ), IntegrableOn (fun s : ℝ => gammaFeatureDeriv C γ p s) (Ioi 0) volume) ∧
    ∫ γ in Ioi (0 : ℝ), (∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ p s) ^ 2) ≤
      ∫ s in Ioi (0 : ℝ), (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (Real.cosh (2 * Real.pi * s))⁻¹ ∧
    ∫ s in Ioi (0 : ℝ), (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (Real.cosh (2 * Real.pi * s))⁻¹ ≤
      gammaMajorantConst C B_max := by
  have hB0 : 0 ≤ B_max := le_trans hp0 hpB
  have hsech_le : ∀ s : ℝ, (Real.cosh (2 * Real.pi * s))⁻¹ ≤ 2 * Real.exp (-2 * Real.pi * s) := fun s => by
    have hc : Real.exp (2 * Real.pi * s) / 2 ≤ Real.cosh (2 * Real.pi * s) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * Real.pi * s))]
    calc (Real.cosh (2 * Real.pi * s))⁻¹ ≤ (Real.exp (2 * Real.pi * s) / 2)⁻¹ := inv_anti₀ (by positivity) hc
      _ = 2 * Real.exp (-2 * Real.pi * s) := by rw [inv_div, show -2 * Real.pi * s = -(2 * Real.pi * s) by ring, Real.exp_neg]; ring
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h0 := laplace_inv_add_exact h2pi; have h2 := integral_Ioi_sq_mul_exp h2pi
  have heq : EqOn (fun s : ℝ => (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (2 * Real.exp (-2 * Real.pi * s)))
      (fun s : ℝ => (4 * Real.pi ^ 2) * Real.exp (-(2 * Real.pi) * s) + (2 * B_max ^ 2 / C ^ 2) * (s ^ 2 * Real.exp (-(2 * Real.pi) * s))) (Ioi 0) :=
    fun s _ => by dsimp only; rw [show -(2 * Real.pi) * s = -2 * Real.pi * s by ring]; ring
  have hexp_int : IntegrableOn (fun s : ℝ => (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (2 * Real.exp (-2 * Real.pi * s))) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((h0.1.const_mul (4 * Real.pi ^ 2)).add (h2.1.const_mul (2 * B_max ^ 2 / C ^ 2))) heq.symm measurableSet_Ioi
  have hexp_val : ∫ s in Ioi (0 : ℝ), (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (2 * Real.exp (-2 * Real.pi * s)) =
      gammaMajorantConst C B_max := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_add (h0.1.const_mul _) (h2.1.const_mul _),
      integral_const_mul, integral_const_mul, h0.2, h2.2]; unfold gammaMajorantConst; field_simp [hC.ne', Real.pi_pos.ne']; ring
  have hsech_int : IntegrableOn (fun s : ℝ => (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (Real.cosh (2 * Real.pi * s))⁻¹) (Ioi 0) volume := by
    have hc : Continuous (fun s : ℝ => (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (Real.cosh (2 * Real.pi * s))⁻¹) :=
      (by fun_prop : Continuous (fun s : ℝ => 2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2)).mul
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀ fun s => (Real.cosh_pos _).ne')
    refine hexp_int.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (Real.cosh_pos _).le))]
    exact mul_le_mul_of_nonneg_left (hsech_le s) (by positivity)
  have hsech_le_const : ∫ s in Ioi (0 : ℝ), (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (Real.cosh (2 * Real.pi * s))⁻¹ ≤
      gammaMajorantConst C B_max := by
    rw [← hexp_val]
    exact setIntegral_mono_on hsech_int hexp_int measurableSet_Ioi fun s _ => mul_le_mul_of_nonneg_left (hsech_le s) (by positivity)
  have hpt_sq : ∀ γ s : ℝ, 0 < γ → 0 < s →
      (gammaFeatureDeriv C γ p s) ^ 2 ≤
        2 * (2 * Real.pi * Real.sinh (2 * Real.pi * s)) ^ 2 * (γ ^ 2 * Real.exp (-(2 * Real.cosh (2 * Real.pi * s)) * γ)) +
        2 * (B_max * (s / C)) ^ 2 * Real.exp (-(2 * Real.cosh (2 * Real.pi * s)) * γ) := fun γ s hγ hs => by
    unfold gammaFeatureDeriv
    have hsq2 : ∀ a b : ℝ, (-(a + b)) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith [sq_nonneg (a - b)]
    have he_le : Real.exp (-γ * Real.cosh (2 * Real.pi * s) - p * diracEnergyS C s) ^ 2 ≤
        Real.exp (-(2 * Real.cosh (2 * Real.pi * s)) * γ) := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have : 0 ≤ p * diracEnergyS C s := by unfold diracEnergyS; positivity
      push_cast; linarith
    have hp_le : (p * (s / C)) ^ 2 ≤ (B_max * (s / C)) ^ 2 := by
      have : p * (s / C) ≤ B_max * (s / C) := mul_le_mul_of_nonneg_right hpB (by positivity)
      nlinarith [show 0 ≤ p * (s / C) by positivity]
    calc (-(γ * (2 * Real.pi * Real.sinh (2 * Real.pi * s)) + p * (s / C)) *
            Real.exp (-γ * Real.cosh (2 * Real.pi * s) - p * diracEnergyS C s)) ^ 2
        = (-(γ * (2 * Real.pi * Real.sinh (2 * Real.pi * s)) + p * (s / C))) ^ 2 *
            Real.exp (-γ * Real.cosh (2 * Real.pi * s) - p * diracEnergyS C s) ^ 2 := mul_pow _ _ 2
      _ ≤ (2 * (γ * (2 * Real.pi * Real.sinh (2 * Real.pi * s))) ^ 2 + 2 * (B_max * (s / C)) ^ 2) *
            Real.exp (-(2 * Real.cosh (2 * Real.pi * s)) * γ) :=
          mul_le_mul (by linarith [hsq2 (γ * (2 * Real.pi * Real.sinh (2 * Real.pi * s))) (p * (s / C))])
            he_le (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hγ_int : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun γ : ℝ => (gammaFeatureDeriv C γ p s) ^ 2) (Ioi 0) volume ∧
      ∫ γ in Ioi (0 : ℝ), (gammaFeatureDeriv C γ p s) ^ 2 ≤
        (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * (Real.cosh (2 * Real.pi * s))⁻¹ := fun s hs => by
    set X := Real.cosh (2 * Real.pi * s); have hX : 0 < X := Real.cosh_pos _; have h2X : 0 < 2 * X := by linarith
    have hi2 := integral_Ioi_sq_mul_exp h2X; have hi0 := laplace_inv_add_exact h2X
    have hmaj : IntegrableOn (fun γ : ℝ => 2 * (2 * Real.pi * Real.sinh (2 * Real.pi * s)) ^ 2 * (γ ^ 2 * Real.exp (-(2 * X) * γ)) +
        2 * (B_max * (s / C)) ^ 2 * Real.exp (-(2 * X) * γ)) (Ioi 0) volume := (hi2.1.const_mul _).add (hi0.1.const_mul _)
    have hc : Continuous (fun γ : ℝ => (gammaFeatureDeriv C γ p s) ^ 2) := by unfold gammaFeatureDeriv; fun_prop
    have hint : IntegrableOn (fun γ : ℝ => (gammaFeatureDeriv C γ p s) ^ 2) (Ioi 0) volume :=
      hmaj.mono' hc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun γ hγ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq γ s hγ hs))
    refine ⟨hint, ?_⟩
    have hmono := setIntegral_mono_on hint hmaj measurableSet_Ioi fun γ hγ => hpt_sq γ s hγ hs
    rw [integral_add (hi2.1.const_mul _) (hi0.1.const_mul _), integral_const_mul, integral_const_mul, hi2.2, hi0.2] at hmono
    have hsh_sq : Real.sinh (2 * Real.pi * s) ^ 2 ≤ X ^ 2 := by dsimp only [X]; nlinarith [Real.cosh_sq_sub_sinh_sq (2 * Real.pi * s)]
    calc ∫ γ in Ioi (0 : ℝ), (gammaFeatureDeriv C γ p s) ^ 2
        ≤ 2 * (2 * Real.pi * Real.sinh (2 * Real.pi * s)) ^ 2 * (2 / (2 * X) ^ 3) + 2 * (B_max * (s / C)) ^ 2 * (2 * X)⁻¹ := hmono
      _ = 2 * Real.pi ^ 2 * (Real.sinh (2 * Real.pi * s) ^ 2 / X ^ 2) * X⁻¹ + (B_max ^ 2 * s ^ 2 / C ^ 2) * X⁻¹ := by
          field_simp [hX.ne', hC.ne']
      _ ≤ 2 * Real.pi ^ 2 * 1 * X⁻¹ + (B_max ^ 2 * s ^ 2 / C ^ 2) * X⁻¹ := by gcongr; exact (div_le_one (sq_pos_of_pos hX)).mpr hsh_sq
      _ = (2 * Real.pi ^ 2 + B_max ^ 2 * s ^ 2 / C ^ 2) * X⁻¹ := by ring
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hc_prod : Continuous (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 p q.2) ^ 2) := by unfold gammaFeatureDeriv diracEnergyS; fun_prop
  have hprod_int : Integrable (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 p q.2) ^ 2) (μ.prod μ) := by
    rw [integrable_prod_iff' hc_prod.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => (hγ_int s hs).1), ?_⟩
    have hmeas_s : AEStronglyMeasurable (fun s : ℝ => ∫ γ in Ioi (0 : ℝ), ‖(gammaFeatureDeriv C γ p s) ^ 2‖) μ :=
      (hc_prod.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    refine hsech_int.mono' hmeas_s ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _)]
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using (hγ_int s hs).2
  have hprod_on : IntegrableOn (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 p q.2) ^ 2) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume := by
    unfold IntegrableOn; rwa [Measure.prod_restrict] at hprod_int
  have hγ_s_int : ∀ γ ∈ Ioi (0 : ℝ),
      IntegrableOn (fun s : ℝ => (gammaFeatureDeriv C γ p s) ^ 2) (Ioi 0) volume ∧
      IntegrableOn (fun s : ℝ => gammaFeatureDeriv C γ p s) (Ioi 0) volume := fun γ (hγ : 0 < γ) => by
    set M := (γ * 2 * Real.pi + p / (2 * Real.pi * C)) * (8 / γ ^ 2)
    have hL1_maj : ∀ s ∈ Ioi (0 : ℝ), |gammaFeatureDeriv C γ p s| ≤ M * Real.exp (-(2 * Real.pi) * s) :=
      fun s hs => abs_gammaFeatureDeriv_le hC hγ hp0 hs
    have hc1 : Continuous (fun s : ℝ => gammaFeatureDeriv C γ p s) := by unfold gammaFeatureDeriv diracEnergyS; fun_prop
    have hL1 : IntegrableOn (fun s : ℝ => gammaFeatureDeriv C γ p s) (Ioi 0) volume :=
      (h0.1.const_mul M).mono' hc1.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => by simpa [Real.norm_eq_abs] using hL1_maj s hs))
    have hL2 : IntegrableOn (fun s : ℝ => (gammaFeatureDeriv C γ p s) ^ 2) (Ioi 0) volume :=
      (h0.1.const_mul (M ^ 2)).mono' (hc1.pow 2).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hexp1 : Real.exp (-(2 * Real.pi) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
          have hsq : (gammaFeatureDeriv C γ p s) ^ 2 ≤ (M * Real.exp (-(2 * Real.pi) * s)) ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (gammaFeatureDeriv C γ p s), show 0 ≤ M * Real.exp (-(2 * Real.pi) * s) by positivity]) (hL1_maj s hs)
          nlinarith [mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ M ^ 2 * Real.exp (-(2 * Real.pi) * s) by positivity)]))
    exact ⟨hL2, hL1⟩
  refine ⟨hprod_on, fun γ hγ => (hγ_s_int γ hγ).1, fun γ hγ => (hγ_s_int γ hγ).2, ?_, hsech_le_const⟩
  rw [show (∫ γ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ p s) ^ 2) =
      ∫ s in Ioi (0 : ℝ), ∫ γ in Ioi (0 : ℝ), (gammaFeatureDeriv C γ p s) ^ 2 from integral_integral_swap hprod_int]
  exact setIntegral_mono_on (by simpa [μ] using hprod_int.integral_prod_right) hsech_int measurableSet_Ioi fun s hs => (hγ_int s hs).2

/-- Finite-head sine coefficient `c_n(ℓ, f) = √(2ℓ/π) ∫_0^{π/ℓ} sin(ℓ n s) f(s) ds`. -/
def finiteSineCoeff (ℓ : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (2 * ℓ / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi / ℓ), Real.sin ((ℓ * (n : ℝ)) * s) * f s

/-- Continuous sine transform `(Sine f)(b) = √(2/π) ∫_0^∞ sin(b s) f(s) ds`. -/
def sineTransform (f : ℝ → ℝ) (b : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), Real.sin (b * s) * f s

private lemma finiteSine_orthonormal_cos {ℓ : ℝ} (hℓ : 0 < ℓ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s in (0 : ℝ)..(Real.pi / ℓ), Real.cos ((ℓ * (k : ℝ)) * s) = 0 := by
  have hk_ne : ℓ * (k : ℝ) ≠ 0 := mul_ne_zero hℓ.ne' (Nat.cast_ne_zero.mpr (by omega))
  have hd : ∀ s ∈ uIcc (0 : ℝ) (Real.pi / ℓ),
      HasDerivAt (fun x => Real.sin ((ℓ * (k : ℝ)) * x) / (ℓ * (k : ℝ))) (Real.cos ((ℓ * (k : ℝ)) * s)) s := fun s _ => by
    convert ((Real.hasDerivAt_sin ((ℓ * (k : ℝ)) * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (ℓ * (k : ℝ)))).div_const (ℓ * (k : ℝ)) using 1; field_simp [hk_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x : ℝ => Real.cos ((ℓ * (k : ℝ)) * x)).intervalIntegrable 0 (Real.pi / ℓ)),
    mul_zero, Real.sin_zero, zero_div, sub_zero, show ℓ * (k : ℝ) * (Real.pi / ℓ) = (k : ℝ) * Real.pi by field_simp [hℓ.ne'], Real.sin_nat_mul_pi, zero_div]

/-- Exact finite-head orthonormality of `√(2ℓ/π) sin(ℓ n s)` on `[0, π/ℓ]`. -/
lemma finiteSine_orthonormal {ℓ : ℝ} (hℓ : 0 < ℓ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (2 * ℓ / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi / ℓ), Real.sin ((ℓ * (n : ℝ)) * s) * Real.sin ((ℓ * (m : ℝ)) * s) = if n = m then 1 else 0 := by
  have hprod : ∀ s : ℝ, Real.sin ((ℓ * (n : ℝ)) * s) * Real.sin ((ℓ * (m : ℝ)) * s) =
      (1 / 2) * (Real.cos ((ℓ * (n : ℝ) - ℓ * (m : ℝ)) * s) - Real.cos ((ℓ * ((n + m : ℕ) : ℝ)) * s)) := fun s => by
    have h1 := Real.cos_sub ((ℓ * (n : ℝ)) * s) ((ℓ * (m : ℝ)) * s); have h2 := Real.cos_add ((ℓ * (n : ℝ)) * s) ((ℓ * (m : ℝ)) * s)
    rw [show (ℓ * (n : ℝ)) * s - (ℓ * (m : ℝ)) * s = (ℓ * (n : ℝ) - ℓ * (m : ℝ)) * s by ring] at h1
    rw [show (ℓ * (n : ℝ)) * s + (ℓ * (m : ℝ)) * s = (ℓ * ((n + m : ℕ) : ℝ)) * s by push_cast; ring] at h2; linarith
  simp_rw [hprod, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ => Real.cos ((ℓ * (n : ℝ) - ℓ * (m : ℝ)) * x)).intervalIntegrable 0 (Real.pi / ℓ))
      ((by fun_prop : Continuous fun x : ℝ => Real.cos ((ℓ * ((n + m : ℕ) : ℝ)) * x)).intervalIntegrable 0 (Real.pi / ℓ)),
    finiteSine_orthonormal_cos hℓ (by omega : 1 ≤ n + m), sub_zero]
  split_ifs with hnm
  · subst hnm; simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hℓ.ne', Real.pi_pos.ne']
  · have hzero : ∫ s in (0 : ℝ)..(Real.pi / ℓ), Real.cos ((ℓ * (n : ℝ) - ℓ * (m : ℝ)) * s) = 0 := by
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · refine (intervalIntegral.integral_congr fun s _ => ?_).trans (finiteSine_orthonormal_cos hℓ (by omega : 1 ≤ m - n))
        rw [← Real.cos_neg]; congr 1; rw [Nat.cast_sub hlt.le]; ring
      · refine (intervalIntegral.integral_congr fun s _ => ?_).trans (finiteSine_orthonormal_cos hℓ (by omega : 1 ≤ n - m))
        congr 1; rw [Nat.cast_sub hgt.le]; ring
    rw [hzero]; ring

/-- Elementary finite-head Bessel inequality `∑_{n ∈ I} c_n(ℓ, f)² ≤ ∫_0^{π/ℓ} f(s)² ds`. -/
theorem finiteSine_bessel_le {ℓ : ℝ} (hℓ : 0 < ℓ) {I : Finset ℕ} (hI : ∀ n ∈ I, 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (Real.pi / ℓ))) :
    ∑ n ∈ I, (finiteSineCoeff ℓ n f) ^ 2 ≤ ∫ s in (0 : ℝ)..(Real.pi / ℓ), (f s) ^ 2 := by
  have hpiℓ : 0 ≤ Real.pi / ℓ := div_nonneg Real.pi_pos.le hℓ.le
  let e : ℕ → ℝ → ℝ := fun n s => Real.sqrt (2 * ℓ / Real.pi) * Real.sin ((ℓ * (n : ℝ)) * s)
  let c : ℕ → ℝ := fun n => finiteSineCoeff ℓ n f
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..(Real.pi / ℓ), (f s - ∑ n ∈ I, c n * e n s) ^ 2 := intervalIntegral.integral_nonneg hpiℓ fun s _ => sq_nonneg _
  have he_int : ∀ n, IntervalIntegrable (fun s => e n s * f s) volume 0 (Real.pi / ℓ) := fun n =>
    (((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn).mul hf).intervalIntegrable_of_Icc hpiℓ
  have hcross : ∫ s in (0 : ℝ)..(Real.pi / ℓ), (∑ n ∈ I, c n * e n s) * f s = ∑ n ∈ I, (c n) ^ 2 := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [intervalIntegral.integral_finset_sum fun n _ => (he_int n).const_mul (c n)]
    refine Finset.sum_congr rfl fun n _ => ?_; rw [intervalIntegral.integral_const_mul]; dsimp only [c, e, finiteSineCoeff]
    rw [show (fun s => Real.sqrt (2 * ℓ / Real.pi) * Real.sin (ℓ * ↑n * s) * f s) = fun s => Real.sqrt (2 * ℓ / Real.pi) * (Real.sin (ℓ * ↑n * s) * f s) by ext s; ring, intervalIntegral.integral_const_mul]; ring
  have hsq_sum : ∫ s in (0 : ℝ)..(Real.pi / ℓ), (∑ n ∈ I, c n * e n s) ^ 2 = ∑ n ∈ I, (c n) ^ 2 := by
    have hexp : ∀ s, (∑ n ∈ I, c n * e n s) ^ 2 = ∑ n ∈ I, ∑ m ∈ I, (c n * c m) * (e n s * e m s) := fun s => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hexp]
    have he_pair : ∀ n m : ℕ, IntervalIntegrable (fun s => (c n * c m) * (e n s * e m s)) volume 0 (Real.pi / ℓ) := fun n m =>
      (by dsimp only [e]; fun_prop : Continuous fun s : ℝ => (c n * c m) * (e n s * e m s)).intervalIntegrable 0 (Real.pi / ℓ)
    rw [intervalIntegral.integral_finset_sum fun n _ => (continuous_finset_sum I fun m _ => by dsimp only [e]; fun_prop).intervalIntegrable 0 (Real.pi / ℓ)]
    refine Finset.sum_congr rfl fun n hn => ?_; rw [intervalIntegral.integral_finset_sum fun m _ => he_pair n m]
    have hinner : ∀ m ∈ I, ∫ s in (0 : ℝ)..(Real.pi / ℓ), (c n * c m) * (e n s * e m s) = if n = m then (c n) ^ 2 else 0 := fun m hm => by
      rw [intervalIntegral.integral_const_mul]
      have hsq : Real.sqrt (2 * ℓ / Real.pi) * Real.sqrt (2 * ℓ / Real.pi) = 2 * ℓ / Real.pi := Real.mul_self_sqrt (by positivity)
      have he2 : (fun s => e n s * e m s) = fun s => (2 * ℓ / Real.pi) * (Real.sin ((ℓ * (n : ℝ)) * s) * Real.sin ((ℓ * (m : ℝ)) * s)) := by
        ext s; dsimp only [e]; rw [show Real.sqrt (2 * ℓ / Real.pi) * Real.sin (ℓ * ↑n * s) * (Real.sqrt (2 * ℓ / Real.pi) * Real.sin (ℓ * ↑m * s)) =
          (Real.sqrt (2 * ℓ / Real.pi) * Real.sqrt (2 * ℓ / Real.pi)) * (Real.sin (ℓ * ↑n * s) * Real.sin (ℓ * ↑m * s)) by ring, hsq]
      rw [he2, intervalIntegral.integral_const_mul, finiteSine_orthonormal hℓ (hI n hn) (hI m hm)]; split_ifs with hnm <;> [subst hnm; skip] <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq I n, if_pos hn]
  have hsum_c : ContinuousOn (fun s => ∑ n ∈ I, c n * e n s) (Icc 0 (Real.pi / ℓ)) :=
    continuousOn_finset_sum I fun n _ => (continuous_const.mul (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
  have hgi1 : IntervalIntegrable (fun s => (f s) ^ 2) volume 0 (Real.pi / ℓ) := (hf.pow 2).intervalIntegrable_of_Icc hpiℓ
  have hgi2 : IntervalIntegrable (fun s => 2 * ((∑ n ∈ I, c n * e n s) * f s)) volume 0 (Real.pi / ℓ) :=
    (continuousOn_const.mul (hsum_c.mul hf)).intervalIntegrable_of_Icc hpiℓ
  have hgi3 : IntervalIntegrable (fun s => (∑ n ∈ I, c n * e n s) ^ 2) volume 0 (Real.pi / ℓ) := (hsum_c.pow 2).intervalIntegrable_of_Icc hpiℓ
  simp_rw [show ∀ s, (f s - ∑ n ∈ I, c n * e n s) ^ 2 = (f s) ^ 2 - 2 * ((∑ n ∈ I, c n * e n s) * f s) + (∑ n ∈ I, c n * e n s) ^ 2 from fun _ => by ring] at hnn
  rw [intervalIntegral.integral_add (hgi1.sub hgi2) hgi3, intervalIntegral.integral_sub hgi1 hgi2, intervalIntegral.integral_const_mul, hcross, hsq_sum] at hnn
  linarith

/-- Elementary Riemann-sum convergence on `(b₀, H]` at mesh `1/k` for any `g` continuous on `[b₀, H]`. -/
theorem riemann_sum_Icc_tendsto {b₀ H : ℝ} (hb₀ : 0 < b₀) (hlt : b₀ < H) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc b₀ H)) :
    Tendsto (fun k : ℕ => (1 / (k : ℝ)) * ∑ n ∈ Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ))), g ((n : ℝ) / (k : ℝ)))
      atTop (𝓝 (∫ b in b₀..H, g b)) := by
  have hHb : 0 < H - b₀ := sub_pos.mpr hlt; have hH_pos : 0 < H := lt_trans hb₀ hlt
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hg
  rcases isCompact_Icc.exists_bound_of_continuousOn hg with ⟨Bg, hBg⟩
  set B0 := max Bg 1; have hB0 : 0 < B0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.uniformContinuousOn_iff] at hunif; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδp⟩ := hunif (ε / (3 * (H - b₀))) (by positivity)
  use max (Nat.ceil (2 / δ) + 2) (Nat.ceil (12 * B0 / ε) + Nat.ceil (4 / (H - b₀)) + 2); intro k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by have : 2 ≤ k := le_trans (by omega) (le_trans (le_max_left _ _) hk); exact_mod_cast (by omega : 0 < k)
  have h1k_lt_δ : 1 / (k : ℝ) < δ := by
    have h1 : Nat.ceil (2 / δ) < k := by have : Nat.ceil (2 / δ) + 2 ≤ k := le_trans (le_max_left _ _) hk; omega
    have h2 : 2 / δ < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [div_lt_iff₀ hk_pos]; have := (div_lt_iff₀ hδ).mp h2; linarith
  have h4k_lt : 4 * B0 / (k : ℝ) < 2 * ε / 3 := by
    have h1 : Nat.ceil (12 * B0 / ε) < k := by have : Nat.ceil (12 * B0 / ε) + Nat.ceil (4 / (H - b₀)) + 2 ≤ k := le_trans (le_max_right _ _) hk; omega
    have h2 : 12 * B0 / ε < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [div_lt_iff₀ hk_pos]; have := (div_lt_iff₀ hε).mp h2; linarith
  set m : ℕ := Nat.ceil (b₀ * (k : ℝ)) + 1; set M : ℕ := Nat.floor (H * (k : ℝ))
  have hm_lb : b₀ ≤ (m : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; dsimp only [m]; push_cast; linarith [Nat.le_ceil (b₀ * (k : ℝ))]
  have hm_ub : (m : ℝ) / (k : ℝ) - b₀ ≤ 2 / (k : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos, add_mul, div_mul_cancel₀ _ hk_pos.ne']; dsimp only [m]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ b₀ * (k : ℝ) by positivity)]
  have hM_ub : (M : ℝ) / (k : ℝ) ≤ H := by rw [div_le_iff₀ hk_pos]; exact Nat.floor_le (by positivity)
  have hM_lb : H - (M : ℝ) / (k : ℝ) ≤ 1 / (k : ℝ) := by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk_pos]; linarith [Nat.lt_floor_add_one (H * (k : ℝ))]
  have hm_le_M : m ≤ M := by
    have h1 : Nat.ceil (4 / (H - b₀)) < k := by have : Nat.ceil (12 * B0 / ε) + Nat.ceil (4 / (H - b₀)) + 2 ≤ k := le_trans (le_max_right _ _) hk; omega
    have hgap : 4 / (H - b₀) < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
    have hmul : 4 < (H - b₀) * (k : ℝ) := by rwa [div_lt_iff₀ hHb, mul_comm] at hgap
    have hreal : (m : ℝ) < (M : ℝ) + 1 := by dsimp only [m, M]; push_cast; linarith [Nat.lt_floor_add_one (H * (k : ℝ)), Nat.ceil_lt_add_one (show 0 ≤ b₀ * (k : ℝ) by positivity)]
    exact Nat.le_of_lt_succ (by exact_mod_cast hreal)
  have hmM_div : (m : ℝ) / (k : ℝ) ≤ (M : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hm_le_M) hk_pos.le
  have hhk : ∀ a b, b₀ ≤ a → a ≤ b → b ≤ H → IntervalIntegrable g volume a b := fun a b ha hab hb =>
    (hg.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hsum_int : ∫ b in ((m : ℝ) / (k : ℝ))..((M : ℝ) / (k : ℝ)), g b =
      ∑ n ∈ Finset.Ico m M, ∫ b in ((n : ℝ) / (k : ℝ))..(((n + 1 : ℕ) : ℝ) / (k : ℝ)), g b :=
    (intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) (f := g) (a := fun n : ℕ => (n : ℝ) / (k : ℝ)) hm_le_M
      fun n hn => hhk _ _ (hm_lb.trans (div_le_div_of_nonneg_right (by exact_mod_cast hn.1) hk_pos.le))
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hk_pos.le)
        ((div_le_div_of_nonneg_right (by exact_mod_cast hn.2) hk_pos.le).trans hM_ub)).symm
  have hsplit : ∫ b in b₀..H, g b = (∫ b in b₀..((m : ℝ) / (k : ℝ)), g b) +
      (∫ b in ((m : ℝ) / (k : ℝ))..((M : ℝ) / (k : ℝ)), g b) + (∫ b in ((M : ℝ) / (k : ℝ))..H, g b) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hhk _ _ le_rfl hm_lb (hmM_div.trans hM_ub)) (hhk _ _ hm_lb hmM_div hM_ub),
      intervalIntegral.integral_add_adjacent_intervals (hhk _ _ le_rfl (hm_lb.trans hmM_div) hM_ub) (hhk _ _ (hm_lb.trans hmM_div) hM_ub le_rfl)]
  have hS_split : (1 / (k : ℝ)) * ∑ n ∈ Finset.Icc m M, g ((n : ℝ) / (k : ℝ)) =
      (1 / (k : ℝ)) * g ((M : ℝ) / (k : ℝ)) + ∑ n ∈ Finset.Ico m M, (1 / (k : ℝ)) * g ((n : ℝ) / (k : ℝ)) := by
    rw [show Finset.Icc m M = insert M (Finset.Ico m M) by ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
  have hmid : |∑ n ∈ Finset.Ico m M, ((1 / (k : ℝ)) * g ((n : ℝ) / (k : ℝ)) -
      ∫ b in ((n : ℝ) / (k : ℝ))..(((n + 1 : ℕ) : ℝ) / (k : ℝ)), g b)| ≤ ε / 3 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ n ∈ Finset.Ico m M, |(1 / (k : ℝ)) * g ((n : ℝ) / (k : ℝ)) -
        ∫ b in ((n : ℝ) / (k : ℝ))..(((n + 1 : ℕ) : ℝ) / (k : ℝ)), g b| ≤ (1 / (k : ℝ)) * (ε / (3 * (H - b₀))) := fun n hn => by
      have hle_step : (n : ℝ) / (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hk_pos.le
      have hn1_le_M : ((n + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (M : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hn).2) hk_pos.le
      have hm_le_n : (m : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hn).1) hk_pos.le
      have hlen : ((n + 1 : ℕ) : ℝ) / (k : ℝ) - (n : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by push_cast; ring
      rw [show (1 / (k : ℝ)) * g ((n : ℝ) / (k : ℝ)) = ∫ _b in ((n : ℝ) / (k : ℝ))..(((n + 1 : ℕ) : ℝ) / (k : ℝ)), g ((n : ℝ) / (k : ℝ)) by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen], ← intervalIntegral.integral_sub intervalIntegrable_const (hhk _ _ (hm_lb.trans hm_le_n) hle_step (hn1_le_M.trans hM_ub)), ← Real.norm_eq_abs]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (3 * (H - b₀))) fun b hb => by
        rw [Set.uIoc_of_le hle_step] at hb
        have h1 : (n : ℝ) / (k : ℝ) ∈ Icc b₀ H := ⟨hm_lb.trans hm_le_n, (hle_step.trans hn1_le_M).trans hM_ub⟩
        have h2 : b ∈ Icc b₀ H := ⟨h1.1.trans hb.1.le, hb.2.trans (hn1_le_M.trans hM_ub)⟩
        exact (show ‖g ((n : ℝ) / (k : ℝ)) - g b‖ < ε / (3 * (H - b₀)) by
          simpa [Real.dist_eq, Real.norm_eq_abs] using hδp _ h1 _ h2 (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hb.1])]; linarith [hb.2, hlen, h1k_lt_δ])).le
      rwa [abs_of_nonneg (by linarith [hlen]), hlen, mul_comm] at hbd
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((M - m : ℕ) : ℝ) * (1 / (k : ℝ)) ≤ H - b₀ := by
      rw [Nat.cast_sub hm_le_M]; linarith [hm_lb, hM_ub, show ((M : ℝ) - (m : ℝ)) * (1 / (k : ℝ)) = (M : ℝ) / (k : ℝ) - (m : ℝ) / (k : ℝ) by ring]
    calc ((M - m : ℕ) : ℝ) * (1 / (k : ℝ) * (ε / (3 * (H - b₀))))
        = (((M - m : ℕ) : ℝ) * (1 / (k : ℝ))) * (ε / (3 * (H - b₀))) := by ring
      _ ≤ (H - b₀) * (ε / (3 * (H - b₀))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ε / 3 := by field_simp [hHb.ne']
  have hgi_end : ∀ a b, b₀ ≤ a → a ≤ b → b ≤ H → |∫ x in a..b, g x| ≤ B0 * (b - a) := fun a b ha hab hb => by
    rw [← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := B0) (a := a) (b := b) (f := g) fun x hx => by
      rw [Set.uIoc_of_le hab] at hx; exact le_trans (hBg x ⟨ha.trans hx.1.le, hx.2.trans hb⟩) (le_max_left _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hbd; exact hbd
  have hend1 := (hgi_end _ _ le_rfl hm_lb (hmM_div.trans hM_ub)).trans (mul_le_mul_of_nonneg_left hm_ub hB0.le)
  have hend2 := (hgi_end _ _ (hm_lb.trans hmM_div) hM_ub le_rfl).trans (mul_le_mul_of_nonneg_left hM_lb hB0.le)
  have hM_pt : |(1 / (k : ℝ)) * g ((M : ℝ) / (k : ℝ))| ≤ B0 * (1 / (k : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans (by simpa [Real.norm_eq_abs] using hBg _ ⟨hm_lb.trans hmM_div, hM_ub⟩) (le_max_left _ _)) (by positivity)
  rw [Real.dist_eq, hS_split, hsplit, hsum_int, show (1 / (k : ℝ)) * g ((M : ℝ) / (k : ℝ)) + (∑ n ∈ Finset.Ico m M, (1 / (k : ℝ)) * g ((n : ℝ) / (k : ℝ))) -
      ((∫ b in b₀..((m : ℝ) / (k : ℝ)), g b) + (∑ n ∈ Finset.Ico m M, ∫ b in ((n : ℝ) / (k : ℝ))..(((n + 1 : ℕ) : ℝ) / (k : ℝ)), g b) + ∫ b in ((M : ℝ) / (k : ℝ))..H, g b) =
      (∑ n ∈ Finset.Ico m M, ((1 / (k : ℝ)) * g ((n : ℝ) / (k : ℝ)) - ∫ b in ((n : ℝ) / (k : ℝ))..(((n + 1 : ℕ) : ℝ) / (k : ℝ)), g b)) +
      ((1 / (k : ℝ)) * g ((M : ℝ) / (k : ℝ)) - (∫ b in b₀..((m : ℝ) / (k : ℝ)), g b) - ∫ b in ((M : ℝ) / (k : ℝ))..H, g b) by rw [Finset.sum_sub_distrib]; ring]
  have htri : ∀ a b c d : ℝ, |a + (b - c - d)| ≤ |a| + |b| + |c| + |d| := fun a b c d => by linarith [abs_add_le a (b - c - d), abs_sub (b - c) d, abs_sub b c]
  exact (htri _ _ _ _).trans_lt (by linarith [hmid, hend1, hend2, hM_pt, h4k_lt, show B0 * (2 / (k : ℝ)) + B0 * (1 / (k : ℝ)) + B0 * (1 / (k : ℝ)) = 4 * B0 / (k : ℝ) by ring])

/-- Continuous sine-transform `L²` contraction on `(b₀, ∞)` proved directly from `finiteSine_bessel_le`
via Riemann-sum passage `ℓ = 1/k ↓ 0` and monotone exhaustion `H → ∞`. -/
theorem sineTransform_L2_le {b₀ : ℝ} (hb₀ : 0 < b₀) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_L1 : IntegrableOn f (Ioi 0) volume)
    (hf_L2 : IntegrableOn (fun s => (f s) ^ 2) (Ioi 0) volume) :
    Continuous (sineTransform f) ∧
    IntegrableOn (fun b => (sineTransform f b) ^ 2) (Ioi b₀) volume ∧
    ∫ b in Ioi b₀, (sineTransform f b) ^ 2 ≤ ∫ s in Ioi (0 : ℝ), (f s) ^ 2 := by
  have hS_cont : Continuous (sineTransform f) :=
    continuous_const.mul <| continuous_of_dominated (μ := volume.restrict (Ioi 0)) (bound := fun s => |f s|)
      (fun b => ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hf_cont).aestronglyMeasurable)
      (fun b => by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _; rw [Real.norm_eq_abs, abs_mul]
                   exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
      hf_L1.abs (Eventually.of_forall fun s => (Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hcomp_bound : ∀ H : ℝ, b₀ ≤ H → ∫ b in b₀..H, (sineTransform f b) ^ 2 ≤ ∫ s in Ioi (0 : ℝ), (f s) ^ 2 := fun H hH => by
    by_cases hEq : b₀ = H
    · subst hEq; rw [intervalIntegral.integral_same]; exact setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
    have hlt : b₀ < H := lt_of_le_of_ne hH hEq
    have hH_pos : 0 < H := lt_trans hb₀ hlt
    have hf_abs : IntegrableOn (fun s : ℝ => |f s|) (Ioi 0) volume := hf_L1.abs
    let g : ℝ → ℝ := fun b => (sineTransform f b) ^ 2
    have hS_lim := riemann_sum_Icc_tendsto hb₀ hlt (hS_cont.pow 2).continuousOn
    let R_k : ℕ → ℝ := fun k => Real.sqrt (2 / Real.pi) * ∫ s in Ioi ((k : ℝ) * Real.pi), |f s|
    have hR_zero : Tendsto R_k atTop (𝓝 0) := by
      have htail : Tendsto (fun R : ℝ => ∫ s in Ioi R, |f s|) atTop (𝓝 0) := by
        have hsub : Tendsto (fun R : ℝ => (∫ s in Ioi (0 : ℝ), |f s|) - ∫ s in (0 : ℝ)..R, |f s|) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), |f s|)).sub (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hf_abs tendsto_id)
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have hu := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hf_abs.mono_set Ioc_subset_Ioi_self) (hf_abs.mono_set (Ioi_subset_Ioi hR))
        rw [Ioc_union_Ioi_eq_Ioi hR] at hu; rw [intervalIntegral.integral_of_le hR, hu]; ring
      simpa [R_k] using (htail.comp (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)).const_mul (Real.sqrt (2 / Real.pi))
    set hL1_int := Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |f s|
    have hS_ub : ∀ᶠ k : ℕ in atTop,
        (1 / (k : ℝ)) * ∑ n ∈ Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ))), g ((n : ℝ) / (k : ℝ)) ≤
          (∫ s in Ioi (0 : ℝ), (f s) ^ 2) + (H + 1) * (2 * hL1_int * R_k k + (R_k k) ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hℓ_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      set m : ℕ := Nat.ceil (b₀ * (k : ℝ)) + 1; set M : ℕ := Nat.floor (H * (k : ℝ))
      have hpiℓ : Real.pi / (1 / (k : ℝ)) = (k : ℝ) * Real.pi := by field_simp [hk_pos.ne']
      have hbes_le : ∑ n ∈ Finset.Icc m M, (finiteSineCoeff (1 / (k : ℝ)) n f) ^ 2 ≤ ∫ s in Ioi (0 : ℝ), (f s) ^ 2 := by
        refine (finiteSine_bessel_le hℓ_pos (fun n hn => le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hn).1) hf_cont.continuousOn).trans ?_
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set hf_L2 (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
      have hdiff_n : ∀ n ∈ Finset.Icc m M,
          (1 / (k : ℝ)) * g ((n : ℝ) / (k : ℝ)) ≤ (finiteSineCoeff (1 / (k : ℝ)) n f) ^ 2 +
            (1 / (k : ℝ)) * (2 * hL1_int * R_k k + (R_k k) ^ 2) := fun n _ => by
        set b := (n : ℝ) / (k : ℝ)
        set a_trunc := Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * f s
        have hfc : (finiteSineCoeff (1 / (k : ℝ)) n f) ^ 2 = (1 / (k : ℝ)) * a_trunc ^ 2 := by
          unfold finiteSineCoeff
          rw [hpiℓ, show 1 / (k : ℝ) * (n : ℝ) = b by dsimp only [b]; ring,
            show 2 * (1 / (k : ℝ)) / Real.pi = (1 / (k : ℝ)) * (2 / Real.pi) by ring,
            Real.sqrt_mul hℓ_pos.le, mul_assoc, mul_pow, Real.sq_sqrt hℓ_pos.le]
        have hi_sin : IntegrableOn (fun s => Real.sin (b * s) * f s) (Ioi 0) volume :=
          hf_abs.mono' ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hf_cont).aestronglyMeasurable
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ => by
              rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))
        have hkpi : 0 ≤ (k : ℝ) * Real.pi := by positivity
        have hdiff_le : |sineTransform f b - a_trunc| ≤ R_k k := by
          have hsp : sineTransform f b - a_trunc = Real.sqrt (2 / Real.pi) * ∫ s in Ioi ((k : ℝ) * Real.pi), Real.sin (b * s) * f s := by
            dsimp only [sineTransform, a_trunc]; rw [← mul_sub]; congr 1
            have hu := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hi_sin.mono_set Ioc_subset_Ioi_self) (hi_sin.mono_set (Ioi_subset_Ioi hkpi))
            rw [Ioc_union_Ioi_eq_Ioi hkpi] at hu; rw [intervalIntegral.integral_of_le hkpi, hu]; ring
          rw [hsp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on
            (hi_sin.mono_set (Ioi_subset_Ioi hkpi)).norm (hf_abs.mono_set (Ioi_subset_Ioi hkpi)) measurableSet_Ioi fun s _ => by
              rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))) (Real.sqrt_nonneg _)
        have ha_le : |a_trunc| ≤ hL1_int := by
          dsimp only [a_trunc, hL1_int]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), intervalIntegral.integral_of_le hkpi, ← Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (Real.sqrt_nonneg _)
          exact (setIntegral_mono_on (hi_sin.mono_set Ioc_subset_Ioi_self).norm (hf_abs.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
            fun s _ => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
            (setIntegral_mono_set hf_abs (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => h.1))
        have hsq_le : g b ≤ a_trunc ^ 2 + (2 * hL1_int * R_k k + (R_k k) ^ 2) := by
          dsimp only [g]; set d := sineTransform f b - a_trunc
          have h1 : sineTransform f b = a_trunc + d := by dsimp only [d]; ring
          have h2 : a_trunc * d ≤ hL1_int * R_k k := (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_mul ha_le hdiff_le (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _))
          have h3 : d ^ 2 ≤ (R_k k) ^ 2 := by rw [← sq_abs d]; exact sq_le_sq' (by linarith [abs_nonneg d, hdiff_le]) hdiff_le
          rw [h1]; nlinarith
        rw [hfc]; nlinarith [mul_le_mul_of_nonneg_left hsq_le hℓ_pos.le]
      have hcard_le : ((Finset.Icc m M).card : ℝ) * (1 / (k : ℝ)) ≤ H + 1 := by
        have hM_le : (M : ℝ) ≤ H * (k : ℝ) := Nat.floor_le (by positivity)
        have hcl : (Finset.Icc m M).card ≤ M + 1 := by rw [Nat.card_Icc]; omega
        have hcl_r : ((Finset.Icc m M).card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcl
        have hcl' : ((Finset.Icc m M).card : ℝ) ≤ H * (k : ℝ) + 1 := by linarith
        calc ((Finset.Icc m M).card : ℝ) * (1 / (k : ℝ)) ≤ (H * (k : ℝ) + 1) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right hcl' hℓ_pos.le
          _ = H + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
          _ ≤ H + 1 := by have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le; linarith
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum hdiff_n) ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hnn_err : 0 ≤ 2 * hL1_int * R_k k + (R_k k) ^ 2 := by
        have h1 : 0 ≤ hL1_int := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
        have h2 : 0 ≤ R_k k := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
        positivity
      nlinarith [mul_le_mul_of_nonneg_right hcard_le hnn_err]
    have hrhs_lim : Tendsto (fun k : ℕ => (∫ s in Ioi (0 : ℝ), (f s) ^ 2) + (H + 1) * (2 * hL1_int * R_k k + (R_k k) ^ 2))
        atTop (𝓝 (∫ s in Ioi (0 : ℝ), (f s) ^ 2)) := by
      have h1 : Tendsto (fun k : ℕ => (H + 1) * (2 * hL1_int * R_k k + (R_k k) ^ 2)) atTop (𝓝 0) := by
        have h := (((hR_zero.const_mul (2 * hL1_int)).add (hR_zero.pow 2)).const_mul (H + 1))
        rwa [mul_zero, zero_pow two_ne_zero, add_zero, mul_zero] at h
      have h2 := (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), (f s) ^ 2)).add h1
      rwa [add_zero] at h2
    exact le_of_tendsto_of_tendsto hS_lim hrhs_lim hS_ub
  have hint_Ioi : IntegrableOn (fun b => (sineTransform f b) ^ 2) (Ioi b₀) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := ∫ s in Ioi (0 : ℝ), (f s) ^ 2) (a := b₀) (l := atTop) (b := id)
      (fun H => ((hS_cont.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop b₀] with H hH
    simpa [Real.norm_of_nonneg (sq_nonneg _), intervalIntegral.integral_of_le hH] using hcomp_bound H hH
  exact ⟨hS_cont, hint_Ioi, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi b₀ hint_Ioi tendsto_id)
    (by filter_upwards [eventually_ge_atTop b₀] with H hH; exact hcomp_bound H hH)⟩

/-- Physical co-moving raw two-point mean `g_F^{co}(S, T)` with exact `π⁻²` normalization. -/
def physicalFeatureMean (C b₀ : ℝ) (Z_Dir : ℝ → ℝ) (S T : ℝ) : ℝ :=
  (1 / Real.pi ^ 2) * (Real.pi / (2 * C)) *
    ∫ γ in Ioi (0 : ℝ), (Real.pi / 2) *
      ∫ b in Ioi b₀, (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b

/-- Finite-length-head truncation `g_{F, ≤ H}^{co}(S, T)` on `(b₀, H]`. -/
def physicalFeatureMeanHead (C b₀ H : ℝ) (Z_Dir : ℝ → ℝ) (S T : ℝ) : ℝ :=
  (1 / Real.pi ^ 2) * (Real.pi / (2 * C)) *
    ∫ γ in Ioi (0 : ℝ), (Real.pi / 2) *
      ∫ b in Ioc b₀ H, (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b

/-- Exact zero scalar mean of the co-moving density source (`g_Z^{co} = 0`). -/
def gZ_co : ℝ := 0
lemma gZ_co_eq_zero : gZ_co = 0 := rfl

private lemma continuousOn_sineTransform_gamma {C p : ℝ} (hC : 0 < C) (hp : 0 ≤ p) :
    ContinuousOn (fun q : ℝ × ℝ => sineTransform (gammaFeatureDeriv C q.1 p) q.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  rintro ⟨γ₀, b₀⟩ ⟨hγ₀ : 0 < γ₀, _⟩
  refine (continuousAt_const.mul (continuousAt_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := fun s => (((2 * γ₀) * 2 * Real.pi + p / (2 * Real.pi * C)) * (8 / (γ₀ / 2) ^ 2)) * Real.exp (-(2 * Real.pi) * s))
    (Eventually.of_forall fun q => ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (by unfold gammaFeatureDeriv diracEnergyS; fun_prop : Continuous _)).aestronglyMeasurable) ?_
    ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(2 * Real.pi) < 0) 0).const_mul _)
    (Eventually.of_forall fun s => by unfold gammaFeatureDeriv diracEnergyS; fun_prop))).continuousWithinAt
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (show (γ₀, b₀) ∈ Ioo (γ₀ / 2) (2 * γ₀) ×ˢ univ from ⟨⟨by linarith, by linarith⟩, trivial⟩)] with q hq
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hq1 : γ₀ / 2 < q.1 := hq.1.1; have hq2 : q.1 < 2 * γ₀ := hq.1.2; have hq0 : 0 < q.1 := by linarith
  rw [Real.norm_eq_abs]; change |Real.sin (q.2 * s) * gammaFeatureDeriv C q.1 p s| ≤ _; rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans <| (abs_gammaFeatureDeriv_le hC hq0 hp hs).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith [Real.pi_pos])
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)) (by positivity) (by positivity)) (Real.exp_pos _).le

private lemma integrableOn_weighted_sine {C b₀ Z₀ B_max S T γ : ℝ} {Z_Dir : ℝ → ℝ} {s_b : Set ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀) (hγ : 0 < γ)
    (hS0 : 0 ≤ S) (hSB : S ≤ B_max) (hT0 : 0 ≤ T) (hTB : T ≤ B_max)
    (hs_m : MeasurableSet s_b) (hs_sub : s_b ⊆ Ioi b₀)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) :
    IntegrableOn (fun b => (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b) s_b volume ∧
    |(Real.pi / 2) * ∫ b in s_b, (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b| ≤
      (Real.pi * Z₀ / (2 * b₀)) * ((∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ S s) ^ 2) + (∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ T s) ^ 2)) / 2 := by
  have hS := gammaFeature_gammaFirst_bound hC hS0 hSB; have hT := gammaFeature_gammaFirst_bound hC hT0 hTB
  have hSinS := sineTransform_L2_le hb₀ (by unfold gammaFeatureDeriv diracEnergyS; fun_prop) (hS.2.2.1 γ hγ) (hS.2.1 γ hγ)
  have hSinT := sineTransform_L2_le hb₀ (by unfold gammaFeatureDeriv diracEnergyS; fun_prop) (hT.2.2.1 γ hγ) (hT.2.1 γ hγ)
  have hpt : ∀ b ∈ Ioi b₀, ‖(Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b‖ ≤
      (Z₀ / b₀) * (((sineTransform (gammaFeatureDeriv C γ S) b) ^ 2 + (sineTransform (gammaFeatureDeriv C γ T) b) ^ 2) / 2) := fun b (hb : b₀ < b) => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hZ_bd b hb).1 (lt_trans hb₀ hb).le), mul_assoc]
    exact mul_le_mul (div_le_div₀ hZ₀ (hZ_bd b hb).2 hb₀ hb.le)
      (by nlinarith [sq_nonneg (|sineTransform (gammaFeatureDeriv C γ S) b| - |sineTransform (gammaFeatureDeriv C γ T) b|),
        sq_abs (sineTransform (gammaFeatureDeriv C γ S) b), sq_abs (sineTransform (gammaFeatureDeriv C γ T) b)])
      (by positivity) (div_nonneg hZ₀ hb₀.le)
  have hmaj_b : IntegrableOn (fun b => (Z₀ / b₀) * (((sineTransform (gammaFeatureDeriv C γ S) b) ^ 2 + (sineTransform (gammaFeatureDeriv C γ T) b) ^ 2) / 2)) (Ioi b₀) volume :=
    ((hSinS.2.1.add hSinT.2.1).div_const 2).const_mul (Z₀ / b₀)
  have hZ_div_meas : AEStronglyMeasurable (fun b : ℝ => Z_Dir b / b) (volume.restrict (Ioi b₀)) := by
    simpa [div_eq_mul_inv] using hZ_meas.mul measurable_id.inv.aestronglyMeasurable
  have hint_all : IntegrableOn (fun b => (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b) (Ioi b₀) volume :=
    hmaj_b.mono' ((hZ_div_meas.mul hSinS.1.aestronglyMeasurable).mul hSinT.1.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
  have hint_s := hint_all.mono_set hs_sub
  refine ⟨hint_s, ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2), ← Real.norm_eq_abs]
  have h1 := ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_s.norm (hmaj_b.mono_set hs_sub) hs_m fun b hb => hpt b (hs_sub hb))).trans
    (setIntegral_mono_set hmaj_b (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hs_sub))
  rw [integral_const_mul, integral_div, integral_add hSinS.2.1 hSinT.2.1] at h1
  calc (Real.pi / 2) * ‖∫ b in s_b, _‖
      ≤ (Real.pi / 2) * ((Z₀ / b₀) * (((∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ S s) ^ 2) + (∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ T s) ^ 2)) / 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add hSinS.2.2 hSinT.2.2) zero_le_two) (by positivity))) (by positivity)
    _ = _ := by ring

/-- Genuine outer `γ`-integrability of the physical feature integrand on any measurable `s_b ⊆ (b₀, ∞)`. -/
theorem integrableOn_physicalFeatureMean_gamma {C b₀ Z₀ B_max S T : ℝ} {Z_Dir : ℝ → ℝ} {s_b : Set ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀)
    (hS0 : 0 ≤ S) (hSB : S ≤ B_max) (hT0 : 0 ≤ T) (hTB : T ≤ B_max)
    (hs_m : MeasurableSet s_b) (hs_sub : s_b ⊆ Ioi b₀)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) :
    IntegrableOn (fun γ : ℝ => (Real.pi / 2) * ∫ b in s_b, (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b) (Ioi 0) volume := by
  have hS := gammaFeature_gammaFirst_bound hC hS0 hSB; have hT := gammaFeature_gammaFirst_bound hC hT0 hTB
  have hS_int : IntegrableOn (fun γ : ℝ => ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ S s) ^ 2) (Ioi 0) volume :=
    (show Integrable (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 S q.2) ^ 2) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) by
      simpa [IntegrableOn, Measure.prod_restrict] using hS.1).integral_prod_left
  have hT_int : IntegrableOn (fun γ : ℝ => ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ T s) ^ 2) (Ioi 0) volume :=
    (show Integrable (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 T q.2) ^ 2) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) by
      simpa [IntegrableOn, Measure.prod_restrict] using hT.1).integral_prod_left
  have hZ_div : AEStronglyMeasurable (fun q : ℝ × ℝ => Z_Dir q.2 / q.2) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict s_b)) := by
    have h1 : AEStronglyMeasurable (fun b : ℝ => Z_Dir b / b) (volume.restrict s_b) := by
      simpa [div_eq_mul_inv] using (hZ_meas.mono_measure (Measure.restrict_mono hs_sub le_rfl)).mul measurable_id.inv.aestronglyMeasurable
    exact h1.comp_snd
  have hSinM : ∀ {p : ℝ}, 0 ≤ p → AEStronglyMeasurable (fun q : ℝ × ℝ => sineTransform (gammaFeatureDeriv C q.1 p) q.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict s_b)) := fun hp => by
    rw [Measure.prod_restrict]
    exact ((continuousOn_sineTransform_gamma hC hp).aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mono_measure
      (Measure.restrict_mono (Set.prod_mono le_rfl (Set.subset_univ s_b)) le_rfl)
  have hγ_meas : AEStronglyMeasurable (fun γ : ℝ => (Real.pi / 2) * ∫ b in s_b, (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b)
      (volume.restrict (Ioi 0)) :=
    ((hZ_div.mul (hSinM hS0)).mul (hSinM hT0)).integral_prod_right'.const_mul (Real.pi / 2)
  exact (((hS_int.add hT_int).const_mul (Real.pi * Z₀ / (2 * b₀))).div_const 2).mono' hγ_meas
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun γ hγ => by
      rw [Real.norm_eq_abs]; exact (integrableOn_weighted_sine hC hb₀ hZ₀ hγ hS0 hSB hT0 hTB hs_m hs_sub hZ_meas hZ_bd).2))

/-- Uniform rank-one bound `|g_F^{co}(S, T)| ≤ Z₀ Q_exp(C, B_max) / (4 C b₀)`. -/
theorem abs_physicalFeatureMean_le {C b₀ Z₀ B_max S T : ℝ} {Z_Dir : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀)
    (hS0 : 0 ≤ S) (hSB : S ≤ B_max) (hT0 : 0 ≤ T) (hTB : T ≤ B_max)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) :
    |physicalFeatureMean C b₀ Z_Dir S T| ≤ Z₀ * gammaMajorantConst C B_max / (4 * C * b₀) := by
  have hS := gammaFeature_gammaFirst_bound hC hS0 hSB; have hT := gammaFeature_gammaFirst_bound hC hT0 hTB
  have hS_int_γ := (show Integrable (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 S q.2) ^ 2) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) by simpa [IntegrableOn, Measure.prod_restrict] using hS.1).integral_prod_left
  have hT_int_γ := (show Integrable (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 T q.2) ^ 2) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) by simpa [IntegrableOn, Measure.prod_restrict] using hT.1).integral_prod_left
  have hi := integrableOn_physicalFeatureMean_gamma hC hb₀ hZ₀ hS0 hSB hT0 hTB measurableSet_Ioi le_rfl hZ_meas hZ_bd
  have hmaj_γ := ((hS_int_γ.add hT_int_γ).const_mul (Real.pi * Z₀ / (2 * b₀))).div_const 2
  have hnorm_le : ‖∫ γ in Ioi (0 : ℝ), (Real.pi / 2) * ∫ b in Ioi b₀, (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b‖ ≤
      (Real.pi * Z₀ / (2 * b₀)) * ((∫ γ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ S s) ^ 2) + (∫ γ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ T s) ^ 2)) / 2 := by
    rw [← integral_add hS_int_γ hT_int_γ, ← integral_const_mul, ← integral_div]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi.norm hmaj_γ measurableSet_Ioi fun γ hγ => by
      rw [Real.norm_eq_abs]; exact (integrableOn_weighted_sine hC hb₀ hZ₀ hγ hS0 hSB hT0 hTB measurableSet_Ioi le_rfl hZ_meas hZ_bd).2)
  have hQ_le : (∫ γ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ S s) ^ 2) + (∫ γ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ T s) ^ 2) ≤ 2 * gammaMajorantConst C B_max := by
    linarith [hS.2.2.2.1.trans hS.2.2.2.2, hT.2.2.2.1.trans hT.2.2.2.2]
  unfold physicalFeatureMean
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / Real.pi ^ 2) * (Real.pi / (2 * C))), ← Real.norm_eq_abs]
  calc (1 / Real.pi ^ 2) * (Real.pi / (2 * C)) * ‖∫ γ in Ioi (0 : ℝ), _‖
      ≤ (1 / Real.pi ^ 2) * (Real.pi / (2 * C)) * ((Real.pi * Z₀ / (2 * b₀)) * (2 * gammaMajorantConst C B_max) / 2) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by positivity)) zero_le_two)) (by positivity)
    _ = Z₀ * gammaMajorantConst C B_max / (4 * C * b₀) := by field_simp [hC.ne', hb₀.ne', Real.pi_pos.ne']; ring

/-- Unconditional complete physical length-tail bound `|g_F^{co} - g_{F, ≤ H}^{co}| ≤ Z_H Q_exp / (4 C H)`. -/
theorem abs_physicalFeatureMean_tail_le {C b₀ H Z₀ Z_H B_max S T : ℝ} {Z_Dir : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hH : b₀ ≤ H) (hZ₀ : 0 ≤ Z₀) (hZ_H : 0 ≤ Z_H)
    (hS0 : 0 ≤ S) (hSB : S ≤ B_max) (hT0 : 0 ≤ T) (hTB : T ≤ B_max)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) (hZ_tail : ∀ b ∈ Ioi H, Z_Dir b ≤ Z_H) :
    |physicalFeatureMean C b₀ Z_Dir S T - physicalFeatureMeanHead C b₀ H Z_Dir S T| ≤
      Z_H * gammaMajorantConst C B_max / (4 * C * H) := by
  have hγ_int_all := integrableOn_physicalFeatureMean_gamma hC hb₀ hZ₀ hS0 hSB hT0 hTB measurableSet_Ioi le_rfl hZ_meas hZ_bd
  have hγ_int_head := integrableOn_physicalFeatureMean_gamma (s_b := Ioc b₀ H) hC hb₀ hZ₀ hS0 hSB hT0 hTB measurableSet_Ioc Ioc_subset_Ioi_self hZ_meas hZ_bd
  have hrew : physicalFeatureMean C b₀ Z_Dir S T - physicalFeatureMeanHead C b₀ H Z_Dir S T = physicalFeatureMean C H Z_Dir S T := by
    unfold physicalFeatureMean physicalFeatureMeanHead
    rw [← mul_sub, ← integral_sub hγ_int_all hγ_int_head]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ => ?_
    rw [← mul_sub]; congr 1
    have hint_b := (integrableOn_weighted_sine hC hb₀ hZ₀ hγ hS0 hSB hT0 hTB measurableSet_Ioi le_rfl hZ_meas hZ_bd).1
    have hsplit := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_b.mono_set Ioc_subset_Ioi_self) (hint_b.mono_set (Ioi_subset_Ioi hH))
    rw [Ioc_union_Ioi_eq_Ioi hH] at hsplit; linarith
  rw [hrew]
  exact abs_physicalFeatureMean_le hC (lt_of_lt_of_le hb₀ hH) hZ_H hS0 hSB hT0 hTB
    (hZ_meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hH) le_rfl))
    (fun b hb => ⟨(hZ_bd b (lt_of_le_of_lt hH hb)).1, hZ_tail b hb⟩)

/-- Both ordered short-arc limits `T * g_F^{co}(B - T, T) → 0` and `T * g_F^{co}(T, B - T) → 0`. -/
theorem mul_physicalFeatureMean_right_tendsto_zero {C b₀ Z₀ B : ℝ} {Z_Dir : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀) (hB : 0 < B)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀))) (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) :
    Tendsto (fun T : ℝ => T * physicalFeatureMean C b₀ Z_Dir (B - T) T) (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero_norm' (a := fun T => (Z₀ * gammaMajorantConst C B / (4 * C * b₀)) * T)
    (by filter_upwards [Ioo_mem_nhdsGT hB] with T hT; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hT.1.le, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_physicalFeatureMean_le hC hb₀ hZ₀ (by linarith [hT.2]) (by linarith [hT.1]) hT.1.le hT.2.le hZ_meas hZ_bd) hT.1.le)
    (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).const_mul (Z₀ * gammaMajorantConst C B / (4 * C * b₀)))

theorem mul_physicalFeatureMean_left_tendsto_zero {C b₀ Z₀ B : ℝ} {Z_Dir : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀) (hB : 0 < B)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀))) (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) :
    Tendsto (fun T : ℝ => T * physicalFeatureMean C b₀ Z_Dir T (B - T)) (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero_norm' (a := fun T => (Z₀ * gammaMajorantConst C B / (4 * C * b₀)) * T)
    (by filter_upwards [Ioo_mem_nhdsGT hB] with T hT; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hT.1.le, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_physicalFeatureMean_le hC hb₀ hZ₀ hT.1.le hT.2.le (by linarith [hT.2]) (by linarith [hT.1]) hZ_meas hZ_bd) hT.1.le)
    (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).const_mul (Z₀ * gammaMajorantConst C B / (4 * C * b₀)))

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
