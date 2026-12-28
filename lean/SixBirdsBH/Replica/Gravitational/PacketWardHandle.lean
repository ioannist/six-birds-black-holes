import SixBirdsBH.Replica.Gravitational.PacketWardAnnulus
import SixBirdsBH.Replica.Gravitational.WallRankSquare
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Exterior Cubic Flatness, Single-Contour Analytic Chord Transfer, and Fixed-`ℓ` Handle Identity

Establishes the fixed-`ℓ` Ward handle coefficient on weighted polynomials `W_p(x) = (a^2 - x^2)^10000 p(x)`:
1. Cubic flatness `|g x| ≤ C * (max 0 (|x| - a))^3` for any `C^3` function vanishing on `[-a, a]`,
   and shared `M^2` decay `M^2 * E[(1/M) ∑_i (max 0 (|X_i| - a))^3] → 0` (`O(M^{-13/24})`),
   discharging both `M^2 * bias hl M (defect hl f) → 0` and the chord replacement `u = lift - v_a`.
2. Entire complex extension `bohrRawQProfileComplex` proved zero-free on `‖z‖ < a cosh(ℓ/2)`
   (`‖H(z)‖ ≥ H(‖z‖) > 0`), safe contour radius `b < R < a cosh(ℓ/2)`, and single-contour
   Fubini representation against `W_{2,M}(z, z) + (W_{1,M}(z) - M G_eq(z))^2`.
3. Real-symmetrized Cauchy–Taylor transfer of the full-polynomial endpoint contraction from
   `PacketWardAnnulus` to `v_a = arcs(f)/H`, yielding `rh.meanCoeff 1 (W_p) = endpointContraction a (arcs(W_p) / H)`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketWard

open Classical MeasureTheory MeasureTheory.Measure Set Filter Real Complex Polynomial Polynomial.Chebyshev
open scoped ENNReal Topology Interval BigOperators
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallChart
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open SixBirdsBH.Replica.Gravitational.BohrBeyEquilibrium
open SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
open SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles

set_option maxHeartbeats 1200000

private theorem poly_map_ofReal_eval_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (P.map Complex.ofRealHom).eval (x : ℂ) = Complex.ofReal (P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private theorem norm_two_pi_I_inv : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

private theorem cont_snd_of_uncurry {E : Type*} [TopologicalSpace E] {F : ℝ → ℝ → E}
    (hF : Continuous (Function.uncurry F)) (x : ℝ) :
    Continuous (fun y : ℝ => F x y) := hF.comp (continuous_const.prodMk continuous_id)

private theorem cont_fst_of_uncurry {E : Type*} [TopologicalSpace E] {F : ℝ → ℝ → E}
    (hF : Continuous (Function.uncurry F)) (y : ℝ) :
    Continuous (fun x : ℝ => F x y) := hF.comp (continuous_id.prodMk continuous_const)

/-! ### Section 1: Exterior Cubic Flatness and `M^2` Distance-Cube Decay -/

section ExteriorCubicFlatness

/-- Distance from `x` to the band `[-a, a]`. -/
def bandDist (a x : ℝ) : ℝ := max 0 (|x| - a)

theorem bandDist_nonneg (a x : ℝ) : 0 ≤ bandDist a x := le_max_left _ _

theorem bandDist_eq_zero_of_abs_le {a x : ℝ} (hx : |x| ≤ a) : bandDist a x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)

theorem bandDist_le_abs_sub {a x y : ℝ} (hy : |y| ≤ a) : bandDist a x ≤ |x - y| := by
  refine max_le (abs_nonneg _) ?_
  have h1 : |x| ≤ |x - y| + |y| := by simpa only [sub_add_cancel] using abs_add_le (x - y) y
  linarith

theorem bandDist_line_le {a x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bandDist a (WallInverse.line x y t) ≤ max (bandDist a x) (bandDist a y) := by
  unfold bandDist WallInverse.line
  have habs : |(1 - t) * x + t * y| ≤ max |x| |y| := by
    calc |(1 - t) * x + t * y|
        ≤ |(1 - t) * x| + |t * y| := abs_add_le _ _
      _ = (1 - t) * |x| + t * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * max |x| |y| + t * max |x| |y| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max |x| |y| := by ring
  refine max_le (le_trans (le_max_left 0 (|x| - a)) (le_max_left _ _)) ?_
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy] at habs
    exact le_trans (by linarith) (le_trans (le_max_right 0 (|y| - a)) (le_max_right _ _))
  · rw [max_eq_left hyx] at habs
    exact le_trans (by linarith) (le_trans (le_max_right 0 (|x| - a)) (le_max_left _ _))

private theorem flat_step_pos {a b R' B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R') (hB : 0 ≤ B)
    {k : ℕ} {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Ioo (-R') R'))
    (hz : EqOn h (fun _ => 0) (band a))
    (hd : ∀ t ∈ Icc (-b) b, |deriv h t| ≤ B * (bandDist a t) ^ k)
    {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    |h x| ≤ B * (bandDist a x) ^ (k + 1) := by
  have hsub : Icc (-b) b ⊆ Ioo (-R') R' := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hseg : Icc a x ⊆ Icc (-b) b := fun t ht => ⟨by linarith [ha, hab, ht.1], by linarith [hxb, ht.2]⟩
  have hdiff : ∀ t ∈ uIcc a x, HasDerivAt h (deriv h t) t := fun t ht =>
    ((hh.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (hsub (hseg (by rwa [uIcc_of_le hax] at ht))))).hasDerivAt
  have hcont_d : ContinuousOn (deriv h) (Icc a x) :=
    (((hh.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn).mono hsub).mono hseg
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hcont_d.intervalIntegrable_of_Icc hax)
  rw [hz ⟨by linarith, le_rfl⟩, sub_zero] at hint
  have hbd : ‖∫ t in a..x, deriv h t‖ ≤ (B * (bandDist a x) ^ k) * |x - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hax] at ht
      have hdt : bandDist a t ≤ bandDist a x := by
        unfold bandDist; rw [abs_of_pos (by linarith [ht.1] : 0 < t), abs_of_pos (by linarith : 0 < x)]
        exact max_le_max_left 0 (by linarith [ht.2])
      rw [Real.norm_eq_abs]
      exact (hd t (hseg ⟨ht.1.le, ht.2⟩)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bandDist_nonneg _ _) hdt k) hB)
  rw [hint, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - a)] at hbd
  have hd_eq : bandDist a x = x - a := by unfold bandDist; rw [abs_of_pos (by linarith : 0 < x), max_eq_right (by linarith)]
  rw [← hd_eq, mul_assoc, ← pow_succ] at hbd; exact hbd

private theorem flat_step {a b R' B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R') (hB : 0 ≤ B)
    {k : ℕ} {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Ioo (-R') R'))
    (hz : EqOn h (fun _ => 0) (band a))
    (hd : ∀ t ∈ Icc (-b) b, |deriv h t| ≤ B * (bandDist a t) ^ k) :
    ∀ x ∈ Icc (-b) b, |h x| ≤ B * (bandDist a x) ^ (k + 1) := fun x hx => by
  by_cases hband : |x| ≤ a
  · rw [hz (abs_le.mp hband), abs_zero]; exact mul_nonneg hB (pow_nonneg (bandDist_nonneg _ _) _)
  · rcases lt_or_gt_of_ne (show x ≠ 0 by intro h0; subst h0; exact hband (by simp [ha.le])) with hxneg | hxpos
    · have hxa : a ≤ -x := by rw [abs_of_neg hxneg] at hband; linarith
      have hneg_cc : ContDiffOn ℝ 1 (fun t => h (-t)) (Ioo (-R') R') :=
        hh.comp contDiff_neg.contDiffOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hneg_z : EqOn (fun t => h (-t)) (fun _ => 0) (band a) := fun t ht => hz ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hneg_d : ∀ t ∈ Icc (-b) b, |deriv (fun s => h (-s)) t| ≤ B * (bandDist a t) ^ k := fun t ht => by
        have hhd := ((hh.differentiableOn one_ne_zero).differentiableAt (x := -t)
          (isOpen_Ioo.mem_nhds ⟨by linarith [ht.2], by linarith [ht.1]⟩)).hasDerivAt
        have hcomp : HasDerivAt (fun s => h (-s)) (-(deriv h (-t))) t := by
          simpa [mul_neg_one] using hhd.comp t (hasDerivAt_neg t)
        rw [hcomp.deriv, abs_neg, show bandDist a t = bandDist a (-t) by unfold bandDist; rw [abs_neg] ]
        exact hd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hres := flat_step_pos ha hab hbR hB hneg_cc hneg_z hneg_d hxa (by linarith [hx.1])
      simpa [bandDist, abs_neg] using hres
    · exact flat_step_pos ha hab hbR hB hh hz hd (by rw [abs_of_pos hxpos] at hband; linarith) hx.2

private theorem deriv_eq_zero_on_band {a R' : ℝ} (ha : 0 < a) (haR : a < R')
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Ioo (-R') R')) (hz : EqOn h (fun _ => 0) (band a)) :
    EqOn (deriv h) (fun _ => 0) (band a) := by
  have hsub : band a ⊆ Ioo (-R') R' := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hopen : EqOn (deriv h) (fun _ => 0) (Ioo (-a) a) := fun t ht => by
    have hev : h =ᶠ[𝓝 t] fun _ => 0 := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
      (fun y hy => hz (Ioo_subset_Icc_self hy))
    rw [hev.deriv_eq, deriv_const]
  have hcont : ContinuousOn (deriv h) (band a) :=
    ((hh.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn).mono hsub
  have hcl : band a ⊆ closure (Ioo (-a) a) := by rw [closure_Ioo (by linarith : -a ≠ a)]
  intro x hx
  haveI : NeBot (𝓝[Ioo (-a) a] x) := mem_closure_iff_nhdsWithin_neBot.mp (hcl hx)
  exact tendsto_nhds_unique ((hcont x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hopen hy).symm))

/-- Cubic flatness on `[-b, b]` for any `C^3` function on `(-R', R')` vanishing on `[-a, a]`. -/
theorem cubic_flat_of_contDiffOn_band {a b R' : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R')
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Ioo (-R') R')) (hz : EqOn g (fun _ => 0) (band a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (-b) b, |g x| ≤ C * (bandDist a x) ^ 3 := by
  have hg1 : ContDiffOn ℝ 1 g (Ioo (-R') R') := hg.of_le (by norm_num)
  have hg'2 : ContDiffOn ℝ 2 (deriv g) (Ioo (-R') R') := hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg'1 : ContDiffOn ℝ 1 (deriv g) (Ioo (-R') R') := hg'2.of_le (by norm_num)
  have hg''1 : ContDiffOn ℝ 1 (deriv (deriv g)) (Ioo (-R') R') := hg'2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg'''0 : ContinuousOn (deriv (deriv (deriv g))) (Icc (-b) b) :=
    ((hg''1.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn).mono
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'''0
  let C : ℝ := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  have h3 : ∀ t ∈ Icc (-b) b, |deriv (deriv (deriv g)) t| ≤ C * (bandDist a t) ^ 0 := fun t ht => by
    rw [pow_zero, mul_one]
    have hBt : |deriv (deriv (deriv g)) t| ≤ B := by simpa [Real.norm_eq_abs] using hB t ht
    exact hBt.trans (le_max_right 0 B)
  have hz1 := deriv_eq_zero_on_band ha (hab.trans_lt hbR) hg1 hz
  have hz2 := deriv_eq_zero_on_band ha (hab.trans_lt hbR) hg'1 hz1
  exact ⟨C, hC, flat_step ha hab hbR hC hg1 hz (flat_step ha hab hbR hC hg'1 hz1 (flat_step ha hab hbR hC hg''1 hz2 h3))⟩

/-- Shared `M^2` cubic exterior-distance decay on `WallInverse.law lam M`:
`M^2 * E[(1/M) ∑_i (bandDist a (X_i))^3] = O(M^{-13/24} + M^2 Pr(rare)) → 0`. -/
theorem ordered_cubic_bandDist_tendsto_zero (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ 2 *
        ∫ X, (M : ℝ)⁻¹ * ∑ i : Fin M, (bandDist (bohrRawRadius lam) (X i)) ^ 3
          ∂WallInverse.law lam M)
      atTop (𝓝 0) := by
  let a := bohrRawRadius lam
  let b := WallInverse.wall lam
  have hb : 0 < b := WallInverse.wall_pos hl
  have hdecay : Tendsto (fun M : ℕ => 6 * (M : ℝ) ^ (-(13 / 24 : ℝ)) +
      b ^ 3 * ((M : ℝ) ^ 2 * (WallInverse.law lam M).real (rare hl M))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(13 / 24 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 24)).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero, add_zero] using (h1.const_mul 6).add ((pow_mul_rare_tendsto_zero bey hl 2).const_mul (b ^ 3))
  refine squeeze_zero' (Eventually.of_forall fun M => mul_nonneg (sq_nonneg _)
    (integral_nonneg fun X => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => pow_nonneg (bandDist_nonneg _ _) 3))) ?_ hdecay
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
  haveI := probability hl hM
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by positivity
  let μ := WallInverse.law lam M
  let E := rare hl M
  have hEm : MeasurableSet E := measurable_rare (D := M) hl
  let g (X : Fin M → ℝ) : ℝ := (M : ℝ)⁻¹ * ∑ i : Fin M, (bandDist a (X i)) ^ 3
  have hdom : Integrable (fun X => 6 * (M : ℝ) ^ (-(61 / 24 : ℝ)) + Set.indicator E (fun _ => b ^ 3) X) μ :=
    (integrable_const _).add ((integrable_const _).indicator hEm)
  have hpt : ∀ᵐ X ∂μ, g X ≤ 6 * (M : ℝ) ^ (-(61 / 24 : ℝ)) + Set.indicator E (fun _ => b ^ 3) X := by
    filter_upwards [inside lam M] with X hX
    by_cases hXE : X ∈ E
    · rw [Set.indicator_of_mem hXE]
      have hterm : ∀ i : Fin M, (bandDist a (X i)) ^ 3 ≤ b ^ 3 := fun i =>
        pow_le_pow_left₀ (bandDist_nonneg _ _) (max_le hb.le (by linarith [hX i, radius_pos hl])) 3
      have hg_le : g X ≤ b ^ 3 :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (inv_nonneg.mpr hMR.le)).trans_eq
          (by simp [inv_mul_cancel_left₀ hMR.ne'])
      linarith [show (0 : ℝ) ≤ 6 * (M : ℝ) ^ (-(61 / 24 : ℝ)) by positivity]
    · rw [Set.indicator_of_notMem hXE, add_zero]
      have hterm : ∀ i : Fin M, (bandDist a (X i)) ^ 3 ≤
          (M : ℝ) ^ (-(5 / 8 : ℝ)) * |X i - classicalLocation hl i| ^ 2 := fun i => by
        have hd1 : bandDist a (X i) ≤ |X i - classicalLocation hl i| :=
          bandDist_le_abs_sub (raw_locations hl i).1
        have hnot : |X i - classicalLocation hl i| ≤ radius i := le_of_not_gt fun hlt => hXE ⟨i, hlt⟩
        have hrad : bandDist a (X i) ≤ (M : ℝ) ^ (-(5 / 8 : ℝ)) :=
          hd1.trans (hnot.trans (by convert radius_le i using 2; norm_num))
        calc (bandDist a (X i)) ^ 3 = bandDist a (X i) * (bandDist a (X i)) ^ 2 := by ring
          _ ≤ (M : ℝ) ^ (-(5 / 8 : ℝ)) * |X i - classicalLocation hl i| ^ 2 :=
            mul_le_mul hrad (pow_le_pow_left₀ (bandDist_nonneg _ _) hd1 2) (sq_nonneg _) (by positivity)
      have hdist := distance_good hl hMpos hXE
      calc g X ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, (M : ℝ) ^ (-(5 / 8 : ℝ)) * |X i - classicalLocation hl i| ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (inv_nonneg.mpr hMR.le)
        _ = (M : ℝ) ^ (-(5 / 8 : ℝ)) * distance2 hl X := by unfold distance2; rw [← Finset.mul_sum]; ring
        _ ≤ (M : ℝ) ^ (-(5 / 8 : ℝ)) * (6 * (M : ℝ) ^ (-(23 / 12 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 6 * (M : ℝ) ^ (-(61 / 24 : ℝ)) := by
            rw [mul_left_comm, ← Real.rpow_add hMR]; congr 2; norm_num
  have hgc : Continuous g := continuous_const.mul (continuous_finset_sum _ fun i _ =>
    ((continuous_const.max (((continuous_apply i).abs).sub continuous_const))).pow 3)
  have hint := integral_mono_ae (wall_int hl hM hgc) hdom hpt
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hEm),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hEm, smul_eq_mul, mul_comm (μ.real E)] at hint
  refine (mul_le_mul_of_nonneg_left hint (sq_nonneg (M : ℝ))).trans_eq ?_
  rw [mul_add, ← mul_assoc, mul_comm ((M : ℝ) ^ 2) 6, mul_assoc,
    show (M : ℝ) ^ (2 : ℕ) = (M : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast (M : ℝ) 2).symm,
    ← Real.rpow_add hMR, show (2 : ℝ) + -(61 / 24 : ℝ) = -(13 / 24 : ℝ) by norm_num]; ring

/-- For any `C^5` test `f`, `WallInverse.defect hl f` is `C^3`, giving `M^2 * bias hl M (defect hl f) → 0`. -/
theorem ordered_sq_bias_defect_tendsto_zero (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ 2 * WallInverse.bias hl M (WallInverse.defect hl f)) atTop (𝓝 0) := by
  have harc4 : ContDiff ℝ 4 (arcs lam f) := by
    simpa using A_smooth (n := 4) (f := f) (by simpa using hf) (bohrRawRadius lam)
  have hlift4 : ContDiff ℝ 4 (WallInverse.lift lam f) := by
    have hq : ContDiff ℝ 4 (bohrRawQProfile lam) := (bohr_raw_q_profile_smooth hl).of_le (by norm_num)
    have hw : ContDiff ℝ 4 (W (WallInverse.wall lam)) := by unfold W; fun_prop
    have ht : ContDiff ℝ 4 (gap lam) :=
      (show ContDiff ℝ 4 smoothTransition from smoothTransition.contDiff (n := 4)).comp
        (show ContDiff ℝ 4 (fun x : ℝ => x ^ 2 - (bohrRawRadius lam) ^ 2) by fun_prop)
    exact ((((hw.pow 2).mul hq).mul harc4)).div (((hw.mul hq).pow 2).add ht) (fun x => (safe_pos hl x).ne')
  have hpot4 : ContDiff ℝ ((3 : ℕ) + 1 : ℕ) (WallInverse.potential lam) := by simpa using WallInverse.regular hl
  have hmarg3 : ContDiff ℝ 3 (WallInverse.marginal hl (WallInverse.lift lam f)) := by
    have h4 : ContDiff ℝ ((3 : ℕ) + 1 : ℕ) (WallInverse.lift lam f) := by simpa using hlift4
    rw [Nat.cast_succ] at h4
    simpa only [WallInverse.marginal, WallInverse.mean, one_mul, WallInverse.chord] using
      averaged_smooth (on_q hl) (p := fun _ => 1) continuous_const h4.deriv'
  have hxi3 : ContDiff ℝ 3 (WallInverse.xi hl (WallInverse.potential lam) (WallInverse.lift lam f)) := by
    rw [Nat.cast_succ] at hpot4
    exact (hpot4.deriv'.mul (hlift4.of_le (by norm_num))).sub (contDiff_const.mul hmarg3)
  have hdef3 : ContDiff ℝ 3 (WallInverse.defect hl f) := hxi3.sub ((hf.of_le (by norm_num)).sub contDiff_const)
  have hsol : EqOn (WallInverse.defect hl f) (fun _ => 0) (band (bohrRawRadius lam)) :=
    WallInverse.solves hl bey (hf.of_le (by norm_num))
  obtain ⟨C, hC, hflat⟩ := cubic_flat_of_contDiffOn_band (radius_pos hl) (band_inside hl).le
    (lt_add_one (WallInverse.wall lam)) hdef3.contDiffOn hsol
  refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using (ordered_cubic_bandDist_tendsto_zero bey hl).const_mul C)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
  haveI := probability hl hM
  have hdef_q : (∫ x, WallInverse.defect hl f x ∂(qLaw hl : Measure ℝ)) = 0 :=
    integral_eq_zero_of_ae ((q_band hl).mono fun x hx => hsol hx)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), WallInverse.bias, ← Real.norm_eq_abs,
    ← mul_assoc, mul_comm C ((M : ℝ) ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hdom : Integrable (fun X : Fin M → ℝ =>
      C * ((M : ℝ)⁻¹ * ∑ i : Fin M, (bandDist (bohrRawRadius lam) (X i)) ^ 3)) (WallInverse.law lam M) :=
    (wall_int hl hM (continuous_const.mul (continuous_finset_sum _ fun i _ =>
      ((continuous_const.max (((continuous_apply i).abs).sub continuous_const))).pow 3))).const_mul C
  refine (norm_integral_le_of_norm_le hdom ?_).trans_eq (integral_const_mul _ _)
  filter_upwards [inside lam M] with X hX
  rw [Real.norm_eq_abs, delta, hdef_q, sub_zero, sample, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc (M : ℝ)⁻¹ * |∑ i : Fin M, WallInverse.defect hl f (X i)|
      ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, |WallInverse.defect hl f (X i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, C * (bandDist (bohrRawRadius lam) (X i)) ^ 3 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hflat (X i) (abs_le.mp (hX i)))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = C * ((M : ℝ)⁻¹ * ∑ i : Fin M, (bandDist (bohrRawRadius lam) (X i)) ^ 3) := by rw [← Finset.mul_sum]; ring

end ExteriorCubicFlatness

/-! ### Section 2: Complex Zero-Free Profile Disk & Analytic Lift `v_a = arcs(f) / H` -/

section ComplexProfile

private def complexRawFactor (q z : ℂ) (n : ℕ) : ℂ :=
  (1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * z ^ 2

/-- Entire holomorphic extension of `bohrRawQProfile lam` to all of `ℂ`. -/
def bohrRawQProfileComplex (lam : ℝ) (z : ℂ) : ℂ :=
  ((1 - canonicalHeatQ lam) * canonicalHeatPochhammer lam : ℂ) *
    ∏' n : ℕ, complexRawFactor (canonicalHeatQ lam : ℂ) z n

private theorem complexRawFactor_hasProdLocallyUniformlyOn {lam : ℝ} (hl : 0 < lam) :
    HasProdLocallyUniformlyOn (fun n (z : ℂ) => complexRawFactor (canonicalHeatQ lam : ℂ) z n)
      (fun z => ∏' n : ℕ, complexRawFactor (canonicalHeatQ lam : ℂ) z n) univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, _, hKnorm⟩ := hK.isBounded.exists_pos_norm_le
  let q := canonicalHeatQ lam
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  let dev : ℕ → ℂ → ℂ := fun n z => (q : ℂ) ^ (n + 1) * (2 + (q : ℂ) ^ (n + 1) - (1 - (q : ℂ)) * z ^ 2)
  have hdev : (fun n (z : ℂ) => complexRawFactor (canonicalHeatQ lam : ℂ) z n) = fun n z => 1 + dev n z := by
    funext n z; unfold complexRawFactor dev; ring
  have hprod : HasProdUniformlyOn (fun n z => 1 + dev n z) (fun z => ∏' n, (1 + dev n z)) K :=
    Summable.hasProdUniformlyOn_nat_one_add hK (f := dev) (u := fun n => q ^ (n + 1) * (3 + (1 - q) * R ^ 2))
      (((summable_geometric_of_lt_one hq0 hq1).mul_right q).congr (fun n => by rw [pow_succ]) |>.mul_right _)
      (Filter.Eventually.of_forall fun n z hz => by
        dsimp only [dev]
        have hpow : ‖(q : ℂ) ^ (n + 1)‖ = q ^ (n + 1) := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
        have hbase : ‖(1 : ℂ) - (q : ℂ)‖ = 1 - q := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rw [norm_mul, hpow]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (pow_nonneg hq0 _)
        · refine (norm_add_le _ _).trans ?_; rw [hpow, Complex.norm_ofNat]; linarith [pow_le_one₀ hq0 hq1.le (n := n + 1)]
        · rw [norm_mul, norm_pow, hbase]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hKnorm z hz) _) (by linarith))
      (fun n => by dsimp only [dev]; fun_prop)
  have hdev_pt : ∀ z, (∏' n : ℕ, complexRawFactor (canonicalHeatQ lam : ℂ) z n) = ∏' n : ℕ, (1 + dev n z) := fun z =>
    congrArg tprod (funext fun n => congrFun (congrFun hdev n) z)
  exact (hdev.symm ▸ hprod).congr_right fun z _ => (hdev_pt z).symm

theorem bohrRawQProfileComplex_differentiable {lam : ℝ} (hl : 0 < lam) :
    Differentiable ℂ (bohrRawQProfileComplex lam) := by
  have hc : Differentiable ℂ (fun z => ∏' n : ℕ, complexRawFactor (canonicalHeatQ lam : ℂ) z n) := by
    rw [← differentiableOn_univ]
    exact (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      (complexRawFactor_hasProdLocallyUniformlyOn hl)).differentiableOn
      (Eventually.of_forall fun p => by unfold complexRawFactor; fun_prop) isOpen_univ
  exact (differentiable_const _).mul hc

theorem bohrRawQProfileComplex_ofReal {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    bohrRawQProfileComplex lam (x : ℂ) = (bohrRawQProfile lam x : ℂ) := by
  let q := canonicalHeatQ lam
  have hp_c := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (complexRawFactor_hasProdLocallyUniformlyOn hl)).tendsto_at (mem_univ (x : ℂ))
  have hreal_prod : ∀ p : Finset ℕ,
      ∏ n ∈ p, complexRawFactor (q : ℂ) (x : ℂ) n =
        ((∏ n ∈ p, ((1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * x ^ 2) : ℝ) : ℂ) := fun p => by
    simp only [complexRawFactor, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  have hmp : Multipliable (fun n : ℕ => (1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * x ^ 2) :=
    ⟨(∏' n : ℕ, complexRawFactor (q : ℂ) (x : ℂ) n).re,
      (Complex.continuous_re.tendsto _ |>.comp hp_c).congr fun p => by
        change (∏ n ∈ p, complexRawFactor (q : ℂ) (x : ℂ) n).re = _; rw [hreal_prod p, Complex.ofReal_re]⟩
  have heq : (∏' n : ℕ, complexRawFactor (q : ℂ) (x : ℂ) n) =
      ((∏' n : ℕ, ((1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * x ^ 2) : ℝ) : ℂ) :=
    tendsto_nhds_unique hp_c ((Complex.continuous_ofReal.tendsto _ |>.comp hmp.hasProd).congr fun p => (hreal_prod p).symm)
  unfold bohrRawQProfileComplex bohrRawQProfile
  rw [heq]; simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]; rfl

theorem bohrRawQProfileComplex_conj {lam : ℝ} (hl : 0 < lam) (z : ℂ) :
    bohrRawQProfileComplex lam (starRingEnd ℂ z) = starRingEnd ℂ (bohrRawQProfileComplex lam z) := by
  let q := canonicalHeatQ lam
  have h1 := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (complexRawFactor_hasProdLocallyUniformlyOn hl)).tendsto_at (mem_univ (starRingEnd ℂ z))
  have h2 := (Complex.continuous_conj.tendsto _).comp
    ((hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      (complexRawFactor_hasProdLocallyUniformlyOn hl)).tendsto_at (mem_univ z))
  have hprod : (∏' n : ℕ, complexRawFactor (q : ℂ) (starRingEnd ℂ z) n) =
      starRingEnd ℂ (∏' n : ℕ, complexRawFactor (q : ℂ) z n) :=
    tendsto_nhds_unique h1 (h2.congr fun p => by
      change starRingEnd ℂ (∏ n ∈ p, complexRawFactor (q : ℂ) z n) = _
      simp only [map_prod, complexRawFactor, map_sub, map_pow, map_add, map_one, map_mul, Complex.conj_ofReal]; rfl)
  unfold bohrRawQProfileComplex
  rw [hprod, map_mul, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Zero-free lower bound on the open complex disk `‖z‖ < a cosh(ℓ/2)`. -/
theorem bohrRawQProfileComplex_norm_ge {lam : ℝ} (hl : 0 < lam) {z : ℂ}
    (hz : ‖z‖ < bohrRawRadius lam * Real.cosh (lam / 2)) :
    bohrRawQProfile lam ‖z‖ ≤ ‖bohrRawQProfileComplex lam z‖ := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hfac_pos : ∀ n : ℕ, 0 ≤ (1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * ‖z‖ ^ 2 := fun n => by
    have hcosh : 2 * √q * Real.cosh (lam / 2) = 1 + q := by
      rw [show √q = Real.exp (-(lam / 2)) by
        unfold q canonicalHeatQ
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring, Real.cosh_eq]
      calc 2 * Real.exp (-(lam / 2)) * ((Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2)
          = Real.exp (-(lam / 2)) * Real.exp (lam / 2) + Real.exp (-(lam / 2)) * Real.exp (-(lam / 2)) := by ring
        _ = 1 + q := by rw [← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; unfold q canonicalHeatQ; congr 2; ring
    have ha_sq : (bohrRawRadius lam) ^ 2 = 4 / (1 - q) := by rw [bohrRawRadius, div_pow, Real.sq_sqrt h1q.le]; norm_num
    have hroot : (1 - q) * q * (bohrRawRadius lam * Real.cosh (lam / 2)) ^ 2 = (1 + q) ^ 2 := by
      rw [← hcosh]; simp only [mul_pow, Real.sq_sqrt hq0.le, ha_sq]; field_simp [h1q.ne']; ring
    have hfirst : 0 ≤ (1 + q) ^ 2 - (1 - q) * q * ‖z‖ ^ 2 := by
      rw [← hroot]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hz.le 2, mul_pos h1q hq0]
    let t := q ^ (n + 1)
    have htq : t ≤ q := by dsimp only [t]; rw [pow_succ]; exact mul_le_of_le_one_left hq0.le (pow_le_one₀ hq0.le hq1.le)
    have hqt : 0 ≤ 1 - q * t := sub_nonneg.mpr (mul_le_one₀ hq1.le (pow_nonneg hq0.le _) (htq.trans hq1.le))
    have hprod_nn : 0 ≤ q * ((1 + t) ^ 2 - (1 - q) * t * ‖z‖ ^ 2) := by
      have hdiff : q * ((1 + t) ^ 2 - (1 - q) * t * ‖z‖ ^ 2) - t * ((1 + q) ^ 2 - (1 - q) * q * ‖z‖ ^ 2) =
          (q - t) * (1 - q * t) := by ring
      nlinarith [mul_nonneg (pow_nonneg hq0.le (n + 1)) hfirst, mul_nonneg (sub_nonneg.mpr htq) hqt]
    exact nonneg_of_mul_nonneg_right hprod_nn hq0
  have hfac_ge : ∀ n : ℕ, (1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * ‖z‖ ^ 2 ≤ ‖complexRawFactor (q : ℂ) z n‖ := fun n => by
    unfold complexRawFactor
    have h1 : ‖((1 + (q : ℂ) ^ (n + 1)) ^ 2 : ℂ)‖ = (1 + q ^ (n + 1)) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h2 : ‖(1 - (q : ℂ)) * (q : ℂ) ^ (n + 1) * z ^ 2‖ = (1 - q) * q ^ (n + 1) * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1q.le, Real.norm_of_nonneg hq0.le]
    linarith [norm_sub_norm_le ((1 + (q : ℂ) ^ (n + 1)) ^ 2) ((1 - (q : ℂ)) * (q : ℂ) ^ (n + 1) * z ^ 2)]
  have hp_z := (continuous_norm.tendsto _).comp
    ((hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (complexRawFactor_hasProdLocallyUniformlyOn hl)).tendsto_at (mem_univ z))
  have hp_r := (continuous_norm.tendsto _).comp
    ((hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (complexRawFactor_hasProdLocallyUniformlyOn hl)).tendsto_at (mem_univ (‖z‖ : ℂ)))
  have hprod_le : ‖∏' n : ℕ, complexRawFactor (q : ℂ) (‖z‖ : ℂ) n‖ ≤ ‖∏' n : ℕ, complexRawFactor (q : ℂ) z n‖ := by
    refine le_of_tendsto_of_tendsto' hp_r hp_z fun p => ?_
    change ‖∏ n ∈ p, complexRawFactor (q : ℂ) (‖z‖ : ℂ) n‖ ≤ ‖∏ n ∈ p, complexRawFactor (q : ℂ) z n‖
    rw [norm_prod, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun n _ => ?_
    have hr : ‖complexRawFactor (q : ℂ) (‖z‖ : ℂ) n‖ = (1 + q ^ (n + 1)) ^ 2 - (1 - q) * q ^ (n + 1) * ‖z‖ ^ 2 := by
      unfold complexRawFactor
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (hfac_pos n)]
    rw [hr]; exact hfac_ge n
  have hnorm_ofReal : ‖bohrRawQProfileComplex lam (‖z‖ : ℂ)‖ = bohrRawQProfile lam ‖z‖ := by
    rw [bohrRawQProfileComplex_ofReal hl ‖z‖, Complex.norm_real,
      Real.norm_of_nonneg (bohr_raw_q_profile_positive_before_root hl (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz)).le]
  rw [← hnorm_ofReal]; unfold bohrRawQProfileComplex
  conv_lhs => rw [norm_mul]
  conv_rhs => rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)

theorem bohrRawQProfileComplex_ne_zero {lam : ℝ} (hl : 0 < lam) {z : ℂ}
    (hz : ‖z‖ < bohrRawRadius lam * Real.cosh (lam / 2)) :
    bohrRawQProfileComplex lam z ≠ 0 := by
  have hpos := bohr_raw_q_profile_positive_before_root hl (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz)
  have hge := bohrRawQProfileComplex_norm_ge hl hz
  intro h0; rw [h0, norm_zero] at hge; linarith

/-- Safe contour radius `R := (b + a cosh(ℓ/2)) / 2` strictly between the hard wall `b`
and the nearest reciprocal-profile pole `a cosh(ℓ/2)`. -/
def handleContourRadius (lam : ℝ) : ℝ :=
  (WallInverse.wall lam + bohrRawRadius lam * Real.cosh (lam / 2)) / 2

theorem wall_lt_root {lam : ℝ} (hl : 0 < lam) :
    WallInverse.wall lam < bohrRawRadius lam * Real.cosh (lam / 2) := by
  have hfac : bohrRawWallFactor (canonicalHeatQ lam) < Real.cosh (lam / 2) := by
    unfold bohrRawWallFactor
    have hlog : -Real.log (canonicalHeatQ lam) = lam := by unfold canonicalHeatQ; rw [Real.log_exp, neg_neg]
    rw [hlog]; linarith [min_le_left ((Real.cosh (lam / 2) - 1) / 4) (lam ^ 2 / 32), Real.one_lt_cosh.mpr (show lam / 2 ≠ 0 by positivity)]
  exact mul_lt_mul_of_pos_left hfac (radius_pos hl)

theorem handleContourRadius_bounds {lam : ℝ} (hl : 0 < lam) :
    WallInverse.wall lam < handleContourRadius lam ∧
      handleContourRadius lam < bohrRawRadius lam * Real.cosh (lam / 2) := by
  have h := wall_lt_root hl; unfold handleContourRadius; constructor <;> linarith

/-- Exact real polynomial agreeing with `WallInverse.arcs lam (fun t => f.eval t)` on all of `ℝ`. -/
def arcsPoly (lam : ℝ) (f : Polynomial ℝ) : Polynomial ℝ :=
  let a := bohrRawRadius lam
  ∑ m ∈ Finset.range f.natDegree,
    Polynomial.C (2 * chebFourierCoeff a (fun t => f.eval t) (m + 1) * a⁻¹) *
      (U ℝ (m : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)

theorem arcsPoly_eval_eq_arcs {lam : ℝ} (hl : 0 < lam) (f : Polynomial ℝ) (x : ℝ) :
    (arcsPoly lam f).eval x = WallInverse.arcs lam (fun t => f.eval t) x := by
  let a := bohrRawRadius lam
  have ha : a ≠ 0 := (radius_pos hl).ne'
  have harcs_const : ∀ c : ℝ, WallInverse.arcs lam (fun _ => c) x = 0 := fun c => by
    unfold WallInverse.arcs WallInverse.A WallInverse.chord; simp only [deriv_const, integral_zero]
  have harcs_add : ∀ {g₁ g₂ : ℝ → ℝ}, ContDiff ℝ 1 g₁ → ContDiff ℝ 1 g₂ →
      WallInverse.arcs lam (fun t => g₁ t + g₂ t) x = WallInverse.arcs lam g₁ x + WallInverse.arcs lam g₂ x := fun {g₁ g₂} h1 h2 => by
    have hch : ∀ y, WallInverse.chord (fun t => g₁ t + g₂ t) x y = WallInverse.chord g₁ x y + WallInverse.chord g₂ x y := fun y => by
      unfold WallInverse.chord
      simp_rw [fun t => deriv_fun_add (h1.differentiable one_ne_zero (WallInverse.line x y t))
        (h2.differentiable one_ne_zero (WallInverse.line x y t))]
      exact integral_add (on_seg.int ((h1.continuous_deriv le_rfl).comp (by unfold WallInverse.line; fun_prop)))
        (on_seg.int ((h2.continuous_deriv le_rfl).comp (by unfold WallInverse.line; fun_prop)))
    unfold WallInverse.arcs WallInverse.A; simp_rw [hch]
    exact integral_add ((on_arc a).int (cont_snd_of_uncurry (chord_cont h1) x))
      ((on_arc a).int (cont_snd_of_uncurry (chord_cont h2) x))
  have harcs_smul : ∀ (c : ℝ) {g : ℝ → ℝ}, ContDiff ℝ 1 g →
      WallInverse.arcs lam (fun t => c * g t) x = c * WallInverse.arcs lam g x := fun c {g} hg => by
    have hch : ∀ y, WallInverse.chord (fun t => c * g t) x y = c * WallInverse.chord g x y := fun y => by
      unfold WallInverse.chord
      simp_rw [fun t => deriv_const_mul c (hg.differentiable one_ne_zero (WallInverse.line x y t))]
      exact integral_const_mul _ _
    unfold WallInverse.arcs WallInverse.A; simp_rw [hch]; exact integral_const_mul _ _
  have harcs_sum : ∀ (s : Finset ℕ) (G : ℕ → ℝ → ℝ), (∀ k ∈ s, ContDiff ℝ 1 (G k)) →
      WallInverse.arcs lam (fun t => ∑ k ∈ s, G k t) x = ∑ k ∈ s, WallInverse.arcs lam (G k) x := by
    intro s G hG
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact harcs_const 0
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [harcs_add (hG k (Finset.mem_insert_self k s)) (ContDiff.sum fun i hi => hG i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hG i (Finset.mem_insert_of_mem hi))]
  have hf_exp : (fun t => f.eval t) = fun t => chebFourierCoeff a (fun s => f.eval s) 0 +
      ∑ k ∈ Finset.Icc 1 f.natDegree, 2 * chebFourierCoeff a (fun s => f.eval s) k * chebTraceMode lam k t :=
    funext (poly_eq_cheb_fourier_sum ha f)
  rw [hf_exp, harcs_add contDiff_const (ContDiff.sum fun k _ => contDiff_const.mul (chebTraceMode_contDiff lam k 1)),
    harcs_const, _root_.zero_add, harcs_sum _ _ (fun k _ => contDiff_const.mul (chebTraceMode_contDiff lam k 1))]
  have hbij : ∑ k ∈ Finset.Icc 1 f.natDegree,
      WallInverse.arcs lam (fun t => 2 * chebFourierCoeff a (fun s => f.eval s) k * chebTraceMode lam k t) x =
      ∑ m ∈ Finset.range f.natDegree,
        WallInverse.arcs lam (fun t => 2 * chebFourierCoeff a (fun s => f.eval s) (m + 1) * chebTraceMode lam (m + 1) t) x := by
    refine (Finset.sum_bij (fun m _ => m + 1)
      (fun m hm => Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have h1 := (Finset.mem_Icc.mp hk).1; have h2 := (Finset.mem_Icc.mp hk).2; omega),
        by dsimp only; have h1 := (Finset.mem_Icc.mp hk).1; omega⟩)
      (fun _ _ => rfl)).symm
  rw [hbij]; unfold arcsPoly; rw [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [harcs_smul _ (chebTraceMode_contDiff lam (m + 1) 1),
    show chebTraceMode lam (m + 1) = bohrWardTraceMode lam m from funext (chebTraceMode_succ lam m),
    arcs_traceMode_eq hl m x]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, a]
  rw [show a⁻¹ * x = x / a from by rw [div_eq_inv_mul] ]; ring

/-- Complex analytic quotient `v_a(z) = arcsPoly(f)(z) / bohrRawQProfileComplex lam z`,
holomorphic on `Metric.ball 0 (a cosh(ℓ/2))`. -/
def analyticLiftComplex (lam : ℝ) (f : Polynomial ℝ) (z : ℂ) : ℂ :=
  ((arcsPoly lam f).map Complex.ofRealHom).eval z / bohrRawQProfileComplex lam z

theorem analyticLiftComplex_differentiableOn {lam : ℝ} (hl : 0 < lam) (f : Polynomial ℝ) :
    DifferentiableOn ℂ (analyticLiftComplex lam f) (Metric.ball 0 (bohrRawRadius lam * Real.cosh (lam / 2))) := by
  intro z hz
  have hz' : ‖z‖ < bohrRawRadius lam * Real.cosh (lam / 2) := by simpa [Metric.mem_ball] using hz
  exact ((((arcsPoly lam f).map Complex.ofRealHom).differentiableAt).div
    (bohrRawQProfileComplex_differentiable hl z) (bohrRawQProfileComplex_ne_zero hl hz')).differentiableWithinAt

theorem analyticLiftComplex_ofReal {lam : ℝ} (hl : 0 < lam) (f : Polynomial ℝ) (x : ℝ) :
    analyticLiftComplex lam f (x : ℂ) =
      ((WallInverse.arcs lam (fun t => f.eval t) x / bohrRawQProfile lam x : ℝ) : ℂ) := by
  unfold analyticLiftComplex
  rw [bohrRawQProfileComplex_ofReal hl x, poly_map_ofReal_eval_ofReal, arcsPoly_eval_eq_arcs hl f x, Complex.ofReal_div]

theorem analyticLiftComplex_conj {lam : ℝ} (hl : 0 < lam) (f : Polynomial ℝ) (z : ℂ) :
    analyticLiftComplex lam f (starRingEnd ℂ z) = starRingEnd ℂ (analyticLiftComplex lam f z) := by
  unfold analyticLiftComplex; rw [map_div₀, bohrRawQProfileComplex_conj hl z]; congr 1
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, _root_.map_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [map_mul, map_pow, Polynomial.coeff_map]; simp only [Complex.ofRealHom_eq_coe, Complex.conj_ofReal]

end ComplexProfile

/-! ### Section 3: Clamped Single-Contour Cauchy Chord and Wall-Lift Replacement -/

section AnalyticChordTransfer

/-- Real clamp onto `[-b, b]`. -/
def clampB (b x : ℝ) : ℝ := max (-b) (min b x)

theorem clampB_mem {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : clampB b x ∈ Icc (-b) b :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampB_eq_self {b x : ℝ} (hx : x ∈ Icc (-b) b) : clampB b x = x := by
  unfold clampB; rw [min_eq_right hx.2, max_eq_right hx.1]

theorem clampB_continuous (b : ℝ) : Continuous (clampB b) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Single-contour Cauchy divided difference `Re((2πi)⁻¹ ∮_{|z|=R} h(z) / ((z - x)(z - y)) dz)`. -/
def cauchyChord (R : ℝ) (h : ℂ → ℂ) (x y : ℝ) : ℝ :=
  ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), h z * ((z - (x : ℂ))⁻¹ * (z - (y : ℂ))⁻¹)).re

/-- Globally continuous clamped Cauchy divided difference agreeing with `cauchyChord R h` on `[-b, b]^2`. -/
def clampedCauchyChord (b R : ℝ) (h : ℂ → ℂ) (x y : ℝ) : ℝ :=
  cauchyChord R h (clampB b x) (clampB b y)

theorem clampedCauchyChord_eq_cauchyChord {b R : ℝ} {h : ℂ → ℂ} {x y : ℝ}
    (hx : x ∈ Icc (-b) b) (hy : y ∈ Icc (-b) b) :
    clampedCauchyChord b R h x y = cauchyChord R h x y := by
  unfold clampedCauchyChord; rw [clampB_eq_self hx, clampB_eq_self hy]

private theorem circleMap_sub_clampB_ge {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R) (x θ : ℝ) :
    R - b ≤ ‖circleMap 0 R θ - (clampB b x : ℂ)‖ := by
  have hR0 : 0 < R := hb.trans_lt hbR
  have hc : ‖circleMap 0 R θ‖ = R := by simp [circleMap, abs_of_pos hR0]
  have h1 : ‖(clampB b x : ℂ)‖ ≤ b := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr (clampB_mem hb x)
  linarith [norm_sub_norm_le (circleMap 0 R θ) (clampB b x : ℂ)]

private theorem circleMap_sub_clampB_ne {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R) (x θ : ℝ) :
    circleMap 0 R θ - (clampB b x : ℂ) ≠ 0 := fun h0 => by
  have h := circleMap_sub_clampB_ge hb hbR x θ; rw [h0, norm_zero] at h; linarith

theorem clampedCauchyChord_continuous {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R)
    {h : ℂ → ℂ} (hh : ContinuousOn h (Metric.sphere 0 R)) :
    Continuous (Function.uncurry (clampedCauchyChord b R h)) := by
  have hR0 : 0 < R := hb.trans_lt hbR
  have hRb : 0 < R - b := sub_pos.mpr hbR
  obtain ⟨Mh, hMh⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hh
  let F : (ℝ × ℝ) → ℝ → ℂ := fun p θ =>
    deriv (circleMap 0 R) θ * (h (circleMap 0 R θ) *
      ((circleMap 0 R θ - (clampB b p.1 : ℂ))⁻¹ * (circleMap 0 R θ - (clampB b p.2 : ℂ))⁻¹))
  have hFcont : Continuous (fun q : (ℝ × ℝ) × ℝ => F q.1 q.2) := by
    have hp1 : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.1) := continuous_fst.comp continuous_fst
    have hp2 : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.2) := continuous_snd.comp continuous_fst
    have hcirc : Continuous (fun q : (ℝ × ℝ) × ℝ => circleMap 0 R q.2) := (continuous_circleMap 0 R).comp continuous_snd
    have hd : Continuous (fun q : (ℝ × ℝ) × ℝ => deriv (circleMap 0 R) q.2) := by simp_rw [deriv_circleMap]; fun_prop
    have hh_c : Continuous (fun q : (ℝ × ℝ) × ℝ => h (circleMap 0 R q.2)) :=
      hh.comp_continuous hcirc fun q => circleMap_mem_sphere 0 hR0.le q.2
    have hinv1 := (hcirc.sub (Complex.continuous_ofReal.comp ((clampB_continuous b).comp hp1))).inv₀
      fun q => circleMap_sub_clampB_ne hb hbR q.1.1 q.2
    have hinv2 := (hcirc.sub (Complex.continuous_ofReal.comp ((clampB_continuous b).comp hp2))).inv₀
      fun q => circleMap_sub_clampB_ne hb hbR q.1.2 q.2
    exact hd.mul (hh_c.mul (hinv1.mul hinv2))
  have hint_c : Continuous (fun p : ℝ × ℝ => ∫ θ in Set.Ioc (0 : ℝ) (2 * π), F p θ) :=
    continuous_of_dominated (bound := fun _ => R * max 0 Mh * (R - b)⁻¹ ^ 2)
      (fun p => (hFcont.comp (continuous_const.prodMk (continuous_id (X := ℝ)))).aestronglyMeasurable)
      (fun p => ae_of_all _ fun θ => by
        dsimp only [F]; rw [deriv_circleMap, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          norm_circleMap_zero, abs_of_pos hR0, norm_inv, norm_inv]
        have hm := (hMh _ (circleMap_mem_sphere 0 hR0.le θ)).trans (le_max_right 0 Mh)
        calc R * (‖h (circleMap 0 R θ)‖ * (‖circleMap 0 R θ - (clampB b p.1 : ℂ)‖⁻¹ *
              ‖circleMap 0 R θ - (clampB b p.2 : ℂ)‖⁻¹))
            ≤ R * (max 0 Mh * ((R - b)⁻¹ * (R - b)⁻¹)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hm (mul_le_mul (inv_anti₀ hRb (circleMap_sub_clampB_ge hb hbR p.1 θ))
                (inv_anti₀ hRb (circleMap_sub_clampB_ge hb hbR p.2 θ)) (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
                (by positivity) (le_max_left 0 Mh)) hR0.le
          _ = R * max 0 Mh * (R - b)⁻¹ ^ 2 := by ring)
      (integrable_const _) (ae_of_all _ fun θ => hFcont.comp ((continuous_id (X := ℝ × ℝ)).prodMk continuous_const))
  exact (Complex.continuous_re.comp (continuous_const.mul hint_c)).congr fun p => by
    unfold Function.uncurry clampedCauchyChord cauchyChord circleIntegral
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]; rfl

theorem cauchyChord_norm_le {b R Mh : ℝ} (hb : 0 ≤ b) (hbR : b < R) (hMh0 : 0 ≤ Mh)
    {h : ℂ → ℂ} (hMh : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖h z‖ ≤ Mh)
    {x y : ℝ} (hx : x ∈ Icc (-b) b) (hy : y ∈ Icc (-b) b) :
    |cauchyChord R h x y| ≤ R * Mh / (R - b) ^ 2 := by
  have hR0 : 0 < R := hb.trans_lt hbR
  have hRb : 0 < R - b := sub_pos.mpr hbR
  have hpi : 0 < π := Real.pi_pos
  unfold cauchyChord
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_two_pi_I_inv]
  have hci : ‖∮ z in C(0, R), h z * ((z - (x : ℂ))⁻¹ * (z - (y : ℂ))⁻¹)‖ ≤ 2 * π * R * (Mh * (R - b)⁻¹ ^ 2) := by
    have h1 := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := R)
      (f := fun z => h z * ((z - (x : ℂ))⁻¹ * (z - (y : ℂ))⁻¹))
      (C := Mh * (R - b)⁻¹ ^ 2) hR0.le fun z hz => by
        have hzs : z ∈ Metric.sphere (0 : ℂ) R := by simpa [abs_of_pos hR0] using hz
        have hsep : ∀ u ∈ Icc (-b) b, R - b ≤ ‖z - (u : ℂ)‖ := fun u hu => by
          have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere] using hzs
          have hu_n : ‖(u : ℂ)‖ ≤ b := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hu
          linarith [norm_sub_norm_le z (u : ℂ)]
        dsimp only; rw [norm_mul, norm_mul, norm_inv, norm_inv]
        calc ‖h z‖ * (‖z - (x : ℂ)‖⁻¹ * ‖z - (y : ℂ)‖⁻¹)
            ≤ Mh * ((R - b)⁻¹ * (R - b)⁻¹) :=
              mul_le_mul (hMh z hzs) (mul_le_mul (inv_anti₀ hRb (hsep x hx)) (inv_anti₀ hRb (hsep y hy))
                (inv_nonneg.mpr (norm_nonneg _)) (by positivity)) (by positivity) hMh0
          _ = Mh * (R - b)⁻¹ ^ 2 := by ring
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  calc (2 * π)⁻¹ * ‖∮ z in C(0, R), h z * ((z - (x : ℂ))⁻¹ * (z - (y : ℂ))⁻¹)‖
      ≤ (2 * π)⁻¹ * (2 * π * R * (Mh * (R - b)⁻¹ ^ 2)) := mul_le_mul_of_nonneg_left hci (by positivity)
    _ = R * Mh / (R - b) ^ 2 := by field_simp [hpi.ne']

theorem cauchyChord_eq_chord {b R R' : ℝ} (hb : 0 < b) (hbR : b < R) (hRR' : R < R')
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R'))
    {x y : ℝ} (hx : x ∈ Icc (-b) b) (hy : y ∈ Icc (-b) b) :
    cauchyChord R h x y = WallInverse.chord (fun t : ℝ => (h (t : ℂ)).re) x y := by
  have hR0 : 0 < R := hb.trans hbR
  have hcl : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 R' := Metric.closedBall_subset_ball hRR'
  have hdiff_cl : DifferentiableOn ℂ h (Metric.closedBall 0 R) := hh.mono hcl
  have hre_c1 : ContDiffOn ℝ 1 (fun t : ℝ => (h (t : ℂ)).re) (Ioo (-R') R') := by
    have hcomp : ContDiffOn ℝ 1 (fun t : ℝ => h (t : ℂ)) (Ioo (-R') R') :=
      ((hh.contDiffOn Metric.isOpen_ball (n := 1)).restrict_scalars ℝ).comp
        Complex.ofRealCLM.contDiff.contDiffOn fun t ht => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ht
    exact Complex.reCLM.contDiff.comp_contDiffOn hcomp
  have hsub : Icc (-b) b ⊆ Ioo (-R') R' := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd_cont : ContinuousOn (deriv (fun u : ℝ => (h (u : ℂ)).re)) (Icc (-b) b) :=
    ((hre_c1.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn).mono hsub
  have hoff : ∀ y' ∈ Icc (-b) b, y' ≠ x → cauchyChord R h x y' = WallInverse.chord (fun t : ℝ => (h (t : ℂ)).re) x y' := by
    intro y' hy' hne
    have hball : ∀ u ∈ Icc (-b) b, (u : ℂ) ∈ Metric.ball (0 : ℂ) R := fun u hu => by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.mpr hu]
    have hCx := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (hball x hx) hdiff_cl.continuousOn (fun z hz => hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hcl (Metric.ball_subset_closedBall hz.1))))
    have hCy := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (hball y' hy') hdiff_cl.continuousOn (fun z hz => hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hcl (Metric.ball_subset_closedBall hz.1))))
    have hne_s : ∀ u ∈ Icc (-b) b, ∀ z ∈ Metric.sphere (0 : ℂ) R, z - (u : ℂ) ≠ 0 := fun u hu z hz h0 => by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have h1 : ‖(u : ℂ)‖ ≤ b := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hu
      have htri := norm_sub_norm_le z (u : ℂ); rw [h0, norm_zero] at htri; linarith
    have hsplit : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        h z * ((z - (x : ℂ))⁻¹ * (z - (y' : ℂ))⁻¹) =
          (((x : ℂ) - (y' : ℂ))⁻¹) * ((z - (x : ℂ))⁻¹ * h z - (z - (y' : ℂ))⁻¹ * h z) := fun z hz => by
      have hxyc : (x : ℂ) - (y' : ℂ) ≠ 0 := by rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
      field_simp [hne_s x hx z hz, hne_s y' hy' z hz, hxyc]; ring
    have hci : ∀ u ∈ Icc (-b) b, CircleIntegrable (fun z => (z - (u : ℂ))⁻¹ * h z) 0 R := fun u hu =>
      ContinuousOn.circleIntegrable hR0.le (((continuousOn_id.sub continuousOn_const).inv₀ (hne_s u hu)).mul
        (hdiff_cl.continuousOn.mono Metric.sphere_subset_closedBall))
    have hc_val : (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), h z * ((z - (x : ℂ))⁻¹ * (z - (y' : ℂ))⁻¹) =
        ((x : ℂ) - (y' : ℂ))⁻¹ * (h (x : ℂ) - h (y' : ℂ)) := by
      rw [circleIntegral.integral_congr hR0.le hsplit, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub (hci x hx) (hci y' hy')]
      have hCx' : (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), (z - (x : ℂ))⁻¹ * h z = h (x : ℂ) := by simpa [smul_eq_mul] using hCx
      have hCy' : (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), (z - (y' : ℂ))⁻¹ * h z = h (y' : ℂ) := by simpa [smul_eq_mul] using hCy
      rw [← mul_assoc, mul_comm (2 * π * I : ℂ)⁻¹, mul_assoc, mul_sub, hCx', hCy']
    have hch_mul : (x - y') * WallInverse.chord (fun t : ℝ => (h (t : ℂ)).re) x y' = (h (x : ℂ)).re - (h (y' : ℂ)).re := by
      have hp : ∀ t, HasDerivAt (WallInverse.line x y') (y' - x) t := fun t => by
        unfold WallInverse.line
        convert (((hasDerivAt_id' t).const_sub 1).mul_const x).add ((hasDerivAt_id' t).mul_const y') using 1; ring
      have hline_mem : ∀ t ∈ Icc (0 : ℝ) 1, WallInverse.line x y' t ∈ Icc (-b) b := fun t ht => by
        unfold WallInverse.line; constructor <;> nlinarith [hx.1, hx.2, hy'.1, hy'.2, ht.1, ht.2]
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => (h ((WallInverse.line x y' s : ℝ) : ℂ)).re)
          (deriv (fun u : ℝ => (h (u : ℂ)).re) (WallInverse.line x y' t) * (y' - x)) t := fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        exact (((hre_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (hsub (hline_mem t ht)))).hasDerivAt).comp t (hp t)
      have hline_c : Continuous (WallInverse.line x y') :=
        ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((hd_cont.comp hline_c.continuousOn hline_mem).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
      rw [intervalIntegral.integral_mul_const] at hftc
      have hseg_eq : (∫ t in (0 : ℝ)..1, deriv (fun u : ℝ => (h (u : ℂ)).re) (WallInverse.line x y' t)) =
          WallInverse.chord (fun u : ℝ => (h (u : ℂ)).re) x y' := by
        unfold WallInverse.chord seg; rw [intervalIntegral.integral_of_le zero_le_one]
      have hl1 : WallInverse.line x y' 1 = y' := by unfold WallInverse.line; ring
      have hl0 : WallInverse.line x y' 0 = x := by unfold WallInverse.line; ring
      rw [hseg_eq, hl1, hl0] at hftc; linarith
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hne))
    rw [hch_mul]; unfold cauchyChord
    rw [hc_val, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.sub_re]
    field_simp [sub_ne_zero.mpr (Ne.symm hne)]
  by_cases hxy : y = x
  · subst hxy
    have hcont_L : ContinuousOn (fun y' => cauchyChord R h y y') (Icc (-b) b) :=
      (cont_snd_of_uncurry (clampedCauchyChord_continuous hb.le hbR
        (hdiff_cl.continuousOn.mono Metric.sphere_subset_closedBall)) y).continuousOn.congr
        fun y' hy' => (clampedCauchyChord_eq_cauchyChord hx hy').symm
    have hcont_R : ContinuousOn (fun y' => WallInverse.chord (fun t : ℝ => (h (t : ℂ)).re) y y') (Icc (-b) b) := by
      obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
      have hlin_in : ∀ y' ∈ Icc (-b) b, ∀ t ∈ Ioc (0 : ℝ) 1, WallInverse.line y y' t ∈ Icc (-b) b := fun y' hy' t ht => by
        unfold WallInverse.line; have ht01 := Ioc_subset_Icc_self ht
        constructor <;> nlinarith [hx.1, hx.2, hy'.1, hy'.2, ht01.1, ht01.2]
      refine continuousOn_of_dominated (bound := fun _ => max 0 Md)
        (fun y' hy' => (hd_cont.comp (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).continuousOn (fun t ht => hlin_in y' hy' t ht)).aestronglyMeasurable measurableSet_Ioc)
        (fun y' hy' => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hMd _ (hlin_in y' hy' t ht)).trans (le_max_right 0 Md))
        (integrable_const _)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
          hd_cont.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
            (fun y' hy' => hlin_in y' hy' t ht))
    let sgn : ℝ := if y ≤ 0 then 1 else -1
    let seq : ℕ → ℝ := fun n => y + sgn * (b / ((n : ℝ) + 2))
    have hstep_pos : ∀ n : ℕ, 0 < b / ((n : ℝ) + 2) := fun n => by positivity
    have hstep_le : ∀ n : ℕ, b / ((n : ℝ) + 2) ≤ b := fun n =>
      div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hseq_mem : ∀ n, seq n ∈ Icc (-b) b := fun n => by
      dsimp only [seq, sgn]; split_ifs with hy0
      · constructor <;> linarith [hx.1, hstep_pos n, hstep_le n]
      · constructor <;> linarith [hx.2, hstep_pos n, hstep_le n]
    have hseq_ne : ∀ n, seq n ≠ y := fun n => by
      dsimp only [seq, sgn]; split_ifs <;> linarith [hstep_pos n]
    have hseq_lim : Tendsto seq atTop (𝓝[Icc (-b) b] y) := by
      have h0 : Tendsto (fun n : ℕ => b / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_zero] using
          ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul b)
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [seq, mul_zero, add_zero] using tendsto_const_nhds.add (h0.const_mul sgn)) (Eventually.of_forall hseq_mem)
    exact tendsto_nhds_unique ((hcont_L y hx).tendsto.comp hseq_lim)
      (((hcont_R y hx).tendsto.comp hseq_lim).congr fun n => (hoff (seq n) (hseq_mem n) (hseq_ne n)).symm)
  · exact hoff y hy hxy

private theorem qLaw_marg_continuous {lam : ℝ} (hl : 0 < lam) {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x : ℝ => ∫ y, F x y ∂(qLaw hl : Measure ℝ)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := Function.uncurry F) (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ band (bohrRawRadius lam)) hF.continuousOn
  refine (continuousOn_of_dominated (s := Icc (x₀ - 1) (x₀ + 1)) (bound := fun _ => max 0 B)
    (fun x _ => (cont_snd_of_uncurry hF x).aestronglyMeasurable)
    (fun x hx => (q_band hl).mono fun y hy => (hB (x, y) ⟨hx, hy⟩).trans (le_max_right 0 B))
    (integrable_const _) (ae_of_all _ fun y => (cont_fst_of_uncurry hF y).continuousOn)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Global continuity of `X ↦ WallInverse.second hl X F` for any globally continuous `F : ℝ → ℝ → ℝ`. -/
theorem second_cont_of_continuous {lam : ℝ} (hl : 0 < lam) (M : ℕ)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun X : Fin M → ℝ => WallInverse.second hl X F) := by
  have hmarg := qLaw_marg_continuous hl hF
  have hdelta_joint : Continuous (fun p : (Fin M → ℝ) × ℝ => delta hl p.1 (F p.2)) := by
    unfold delta sample
    exact (continuous_const.mul (continuous_finset_sum _ fun j _ =>
      hF.comp (continuous_snd.prodMk ((continuous_apply j).comp continuous_fst)))).sub (hmarg.comp continuous_snd)
  have houter : Continuous (fun X : Fin M → ℝ => ∫ x, delta hl X (F x) ∂(qLaw hl : Measure ℝ)) := by
    rw [continuous_iff_continuousAt]; intro X₀
    obtain ⟨B, hB⟩ := ((isCompact_closedBall X₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      (f := fun p : (Fin M → ℝ) × ℝ => delta hl p.1 (F p.2)) (s := Metric.closedBall X₀ 1 ×ˢ band (bohrRawRadius lam))
      hdelta_joint.continuousOn
    refine (continuousOn_of_dominated (s := Metric.closedBall X₀ 1) (bound := fun _ => max 0 B)
      (fun X _ => (hdelta_joint.comp (continuous_const.prodMk (continuous_id (X := ℝ)))).aestronglyMeasurable)
      (fun X hX => (q_band hl).mono fun x hx => (hB (X, x) ⟨hX, hx⟩).trans (le_max_right 0 B))
      (integrable_const _) (ae_of_all _ fun x => (hdelta_joint.comp ((continuous_id (X := Fin M → ℝ)).prodMk continuous_const)).continuousOn)).continuousAt
      (Metric.closedBall_mem_nhds X₀ zero_lt_one)
  unfold WallInverse.second delta sample
  exact (continuous_const.mul (continuous_finset_sum _ fun i _ =>
    hdelta_joint.comp ((continuous_id (X := Fin M → ℝ)).prodMk (continuous_apply i)))).sub houter

/-- **Wall-Lift to Analytic-Lift Chord Replacement (`u = lift lam f - analyticLift lam f`).** -/
theorem ordered_sq_error_sub_clampedCauchyChord_tendsto_zero (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    (f : Polynomial ℝ) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ 2 *
        (WallInverse.error hl M (WallInverse.lift lam (fun t => f.eval t)) -
          ∫ X, WallInverse.second hl X
              (clampedCauchyChord (WallInverse.wall lam) (handleContourRadius lam) (analyticLiftComplex lam f))
            ∂WallInverse.law lam M))
      atTop (𝓝 0) := by
  let a := bohrRawRadius lam
  let b := WallInverse.wall lam
  let R := handleContourRadius lam
  let R' := (R + a * Real.cosh (lam / 2)) / 2
  have ha : 0 < a := radius_pos hl
  have hb : 0 < b := WallInverse.wall_pos hl
  have ⟨hbR, hRroot⟩ := handleContourRadius_bounds hl
  have hRR' : R < R' := by dsimp only [R']; linarith
  have hR'root : R' < a * Real.cosh (lam / 2) := by dsimp only [R']; linarith
  let v_w : ℝ → ℝ := WallInverse.lift lam (fun t => f.eval t)
  let v_a : ℝ → ℝ := fun t => (analyticLiftComplex lam f (t : ℂ)).re
  let u : ℝ → ℝ := fun t => v_w t - v_a t
  have harc_inf : ContDiff ℝ ⊤ (arcs lam (fun t => f.eval t)) := by
    rw [show arcs lam (fun t => f.eval t) = fun t => (arcsPoly lam f).eval t from funext fun t => (arcsPoly_eval_eq_arcs hl f t).symm]
    simpa only [Polynomial.coe_aeval_eq_eval] using (arcsPoly lam f).contDiff_aeval (𝕜 := ℝ) ⊤
  have hvw4 : ContDiff ℝ 4 v_w := by
    have hq : ContDiff ℝ 4 (bohrRawQProfile lam) := (bohr_raw_q_profile_smooth hl).of_le (by norm_num)
    have hw : ContDiff ℝ 4 (W b) := by unfold W; fun_prop
    have ht : ContDiff ℝ 4 (gap lam) := (show ContDiff ℝ 4 smoothTransition from smoothTransition.contDiff (n := 4)).comp
      (show ContDiff ℝ 4 (fun x : ℝ => x ^ 2 - a ^ 2) by fun_prop)
    exact ((((hw.pow 2).mul hq).mul (harc_inf.of_le (by norm_num)))).div (((hw.mul hq).pow 2).add ht) (fun x => (safe_pos hl x).ne')
  have hdiff_R' : DifferentiableOn ℂ (analyticLiftComplex lam f) (Metric.ball 0 R') :=
    (analyticLiftComplex_differentiableOn hl f).mono (Metric.ball_subset_ball hR'root.le)
  have hva4 : ContDiffOn ℝ 4 v_a (Ioo (-R') R') := by
    have hcomp : ContDiffOn ℝ 4 (fun t : ℝ => analyticLiftComplex lam f (t : ℂ)) (Ioo (-R') R') :=
      ((hdiff_R'.contDiffOn Metric.isOpen_ball (n := 4)).restrict_scalars ℝ).comp
        Complex.ofRealCLM.contDiff.contDiffOn fun t ht => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ht
    exact Complex.reCLM.contDiff.comp_contDiffOn hcomp
  have hu4 : ContDiffOn ℝ 4 u (Ioo (-R') R') := hvw4.contDiffOn.sub hva4
  have hu_zero : EqOn u (fun _ => 0) (band a) := fun x hx => by
    have hx_abs : |x| ≤ a := abs_le.mpr hx
    dsimp only [u, v_w, v_a]; rw [analyticLiftComplex_ofReal hl f x, Complex.ofReal_re]
    unfold WallInverse.lift safe; rw [gap_band hx_abs, add_zero]
    field_simp [(bohr_raw_q_profile_positive hl hx_abs).ne', (in_wall hl hx_abs).ne']; ring
  have hu'3 : ContDiffOn ℝ 3 (deriv u) (Ioo (-R') R') := hu4.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hu'_zero := deriv_eq_zero_on_band ha ((band_inside hl).trans (hbR.trans hRR')) (hu4.of_le (by norm_num)) hu_zero
  obtain ⟨Cu, hCu, hflat⟩ := cubic_flat_of_contDiffOn_band ha (band_inside hl).le (hbR.trans hRR') hu'3 hu'_zero
  let F_w := WallInverse.chord v_w
  let F_a := clampedCauchyChord b R (analyticLiftComplex lam f)
  have hF_w_c : Continuous (Function.uncurry F_w) := chord_cont (hvw4.of_le (by norm_num))
  have hF_a_c : Continuous (Function.uncurry F_a) :=
    clampedCauchyChord_continuous hb.le hbR
      (hdiff_R'.continuousOn.mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hRR')))
  have hdiff_pt : ∀ x ∈ Icc (-b) b, ∀ y ∈ Icc (-b) b,
      |F_w x y - F_a x y| ≤ Cu * ((bandDist a x) ^ 3 + (bandDist a y) ^ 3) := fun x hx y hy => by
    dsimp only [F_w, F_a]
    rw [clampedCauchyChord_eq_cauchyChord hx hy, cauchyChord_eq_chord hb hbR hRR' hdiff_R' hx hy]
    have hsub : Icc (-b) b ⊆ Ioo (-R') R' := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hline_mem : ∀ t ∈ Ioc (0 : ℝ) 1, WallInverse.line x y t ∈ Icc (-b) b := fun t ht => by
      unfold WallInverse.line; have ht01 := Ioc_subset_Icc_self ht
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, ht01.1, ht01.2]
    have hi_w : Integrable (fun t => deriv v_w (WallInverse.line x y t)) seg :=
      on_seg.int ((hvw4.continuous_deriv (by norm_num)).comp (by unfold WallInverse.line; fun_prop))
    have hi_a : Integrable (fun t => deriv v_a (WallInverse.line x y t)) seg := by
      have hd_cont : ContinuousOn (deriv v_a) (Icc (-b) b) :=
        ((hva4.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn).mono hsub
      obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
      exact (integrable_const (max 0 Md)).mono'
        ((hd_cont.comp (by unfold WallInverse.line; fun_prop : Continuous (WallInverse.line x y)).continuousOn hline_mem).aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hMd _ (hline_mem t ht)).trans (le_max_right 0 Md))
    unfold WallInverse.chord; rw [← integral_sub hi_w hi_a, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by
      have h1 : seg.real univ = 1 := by unfold seg; rw [Measure.real, restrict_apply_univ, Real.volume_Ioc]; norm_num
      rw [h1, mul_one])
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hmem := hline_mem t ht
    have hdu : deriv v_w (WallInverse.line x y t) - deriv v_a (WallInverse.line x y t) = deriv u (WallInverse.line x y t) :=
      (deriv_sub ((hvw4.differentiable (by norm_num)) _)
        (((hva4.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (hsub hmem)))).symm
    rw [hdu, Real.norm_eq_abs]
    have hpow_le : (bandDist a (WallInverse.line x y t)) ^ 3 ≤ (bandDist a x) ^ 3 + (bandDist a y) ^ 3 := by
      have h1 := pow_le_pow_left₀ (bandDist_nonneg _ _) (bandDist_line_le (a := a) (x := x) (y := y) (t := t) ht.1.le ht.2) 3
      rcases le_total (bandDist a x) (bandDist a y) with hxy | hyx
      · rw [max_eq_right hxy] at h1; linarith [pow_nonneg (bandDist_nonneg a x) 3]
      · rw [max_eq_left hyx] at h1; linarith [pow_nonneg (bandDist_nonneg a y) 3]
    exact (hflat _ hmem).trans (mul_le_mul_of_nonneg_left hpow_le hCu)
  refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using (ordered_cubic_bandDist_tendsto_zero bey hl).const_mul (4 * Cu))
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
  haveI := probability hl hM
  have hMpos : (0 : ℝ) < M := by positivity
  let μ := WallInverse.law lam M
  have hi_w : Integrable (fun X => WallInverse.second hl X F_w) μ := wall_int hl hM (second_cont_of_continuous hl M hF_w_c)
  have hi_a : Integrable (fun X => WallInverse.second hl X F_a) μ := wall_int hl hM (second_cont_of_continuous hl M hF_a_c)
  have hdom : Integrable (fun X : Fin M → ℝ => 4 * Cu * ((M : ℝ)⁻¹ * ∑ i : Fin M, (bandDist a (X i)) ^ 3)) μ :=
    (wall_int hl hM (continuous_const.mul (continuous_finset_sum _ fun i _ =>
      ((continuous_const.max (((continuous_apply i).abs).sub continuous_const))).pow 3))).const_mul (4 * Cu)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), WallInverse.error, ← integral_sub hi_w hi_a,
    ← Real.norm_eq_abs, ← mul_assoc, mul_comm (4 * Cu) ((M : ℝ) ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le hdom ?_).trans_eq (integral_const_mul _ _)) (sq_nonneg _)
  filter_upwards [inside lam M] with X hX
  rw [Real.norm_eq_abs]
  have hdelta_diff : ∀ x ∈ Icc (-b) b,
      |delta hl X (F_w x) - delta hl X (F_a x)| ≤
        Cu * ((bandDist a x) ^ 3 + (M : ℝ)⁻¹ * ∑ j : Fin M, (bandDist a (X j)) ^ 3) + Cu * (bandDist a x) ^ 3 := fun x hx => by
    have h1 : delta hl X (F_w x) - delta hl X (F_a x) =
        (M : ℝ)⁻¹ * ∑ j : Fin M, (F_w x (X j) - F_a x (X j)) - ∫ y, (F_w x y - F_a x y) ∂(qLaw hl : Measure ℝ) := by
      have hiFw : Integrable (fun y => F_w x y) (qLaw hl : Measure ℝ) := (on_q hl).int (cont_snd_of_uncurry hF_w_c x)
      have hiFa : Integrable (fun y => F_a x y) (qLaw hl : Measure ℝ) := (on_q hl).int (cont_snd_of_uncurry hF_a_c x)
      unfold delta sample; rw [integral_sub hiFw hiFa, Finset.sum_sub_distrib, mul_sub]; ring
    rw [h1]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hMpos.le)]
      calc (M : ℝ)⁻¹ * |∑ j : Fin M, (F_w x (X j) - F_a x (X j))|
          ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, |F_w x (X j) - F_a x (X j)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hMpos.le)
        _ ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, Cu * ((bandDist a x) ^ 3 + (bandDist a (X j)) ^ 3) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hdiff_pt x hx (X j) (abs_le.mp (hX j)))
              (inv_nonneg.mpr hMpos.le)
        _ = Cu * ((bandDist a x) ^ 3 + (M : ℝ)⁻¹ * ∑ j : Fin M, (bandDist a (X j)) ^ 3) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hMpos.ne']
    · rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ, mul_one])
      filter_upwards [q_band hl] with y hy
      have hbd := hdiff_pt x hx y ⟨by linarith [hy.1, band_inside hl], by linarith [hy.2, band_inside hl]⟩
      rw [bandDist_eq_zero_of_abs_le (abs_le.mpr hy)] at hbd; simpa using hbd
  have hsplit_out : WallInverse.second hl X F_w - WallInverse.second hl X F_a =
      (M : ℝ)⁻¹ * ∑ i : Fin M, (delta hl X (F_w (X i)) - delta hl X (F_a (X i))) -
        ∫ x, (delta hl X (F_w x) - delta hl X (F_a x)) ∂(qLaw hl : Measure ℝ) := by
    have hiOw : Integrable (fun x => delta hl X (F_w x)) (qLaw hl : Measure ℝ) := (on_q hl).int (delta_cont hl X hF_w_c)
    have hiOa : Integrable (fun x => delta hl X (F_a x)) (qLaw hl : Measure ℝ) := (on_q hl).int (delta_cont hl X hF_a_c)
    change ((M : ℝ)⁻¹ * ∑ i : Fin M, delta hl X (F_w (X i)) - ∫ x, delta hl X (F_w x) ∂(qLaw hl : Measure ℝ)) -
      ((M : ℝ)⁻¹ * ∑ i : Fin M, delta hl X (F_a (X i)) - ∫ x, delta hl X (F_a x) ∂(qLaw hl : Measure ℝ)) = _
    rw [integral_sub hiOw hiOa, Finset.sum_sub_distrib, mul_sub]; ring
  rw [hsplit_out]; refine (abs_sub _ _).trans ?_
  have hterm1 : |(M : ℝ)⁻¹ * ∑ i : Fin M, (delta hl X (F_w (X i)) - delta hl X (F_a (X i)))| ≤
      3 * Cu * ((M : ℝ)⁻¹ * ∑ i : Fin M, (bandDist a (X i)) ^ 3) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hMpos.le)]
    calc (M : ℝ)⁻¹ * |∑ i : Fin M, (delta hl X (F_w (X i)) - delta hl X (F_a (X i)))|
        ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, |delta hl X (F_w (X i)) - delta hl X (F_a (X i))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hMpos.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
            (Cu * ((bandDist a (X i)) ^ 3 + (M : ℝ)⁻¹ * ∑ j : Fin M, (bandDist a (X j)) ^ 3) + Cu * (bandDist a (X i)) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdelta_diff (X i) (abs_le.mp (hX i)))
            (inv_nonneg.mpr hMpos.le)
      _ = 3 * Cu * ((M : ℝ)⁻¹ * ∑ i : Fin M, (bandDist a (X i)) ^ 3) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [hMpos.ne']; ring
  have hterm2 : |∫ x, (delta hl X (F_w x) - delta hl X (F_a x)) ∂(qLaw hl : Measure ℝ)| ≤
      Cu * ((M : ℝ)⁻¹ * ∑ i : Fin M, (bandDist a (X i)) ^ 3) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ, mul_one])
    filter_upwards [q_band hl] with x hx
    have h1 := hdelta_diff x ⟨by linarith [hx.1, band_inside hl], by linarith [hx.2, band_inside hl]⟩
    rw [bandDist_eq_zero_of_abs_le (abs_le.mpr hx)] at h1; simpa using h1
  linarith

end AnalyticChordTransfer

/-! ### Section 4: Single-Contour `W_{2,M}(z, z)` Fubini Identity & Real-Symmetrized Taylor Transfer -/

section SingleContourHandleLimit

/-- Equilibrium Cauchy–Stieltjes transform `G_eq(z) = ∫ (z - t)⁻¹ dμ_q(t)`. -/
def eqStieltjes (lam : ℝ) (hl : 0 < lam) (z : ℂ) : ℂ :=
  ∫ t, (z - (t : ℂ))⁻¹ ∂(qLaw hl : Measure ℝ)

/-- Limiting single-contour handle functional `Re((2πi)⁻¹ ∮_{|z|=R} h(z) W_2^{V;{0}}(z, z) dz)`. -/
def bgHandleContour {lam : ℝ} {hl : 0 < lam} (bg : BGProp11Input lam hl) (R : ℝ) (h : ℂ → ℂ) : ℝ :=
  ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R), h z * (bgExpansionOfNative bg).W2Coeff 0 z z).re

private theorem eqStieltjes_circle_continuous {lam R : ℝ} (hl : 0 < lam) (hbR : WallInverse.wall lam < R) :
    Continuous (fun θ : ℝ => eqStieltjes lam hl (circleMap 0 R θ)) := by
  let b := WallInverse.wall lam
  have hb : 0 < b := WallInverse.wall_pos hl
  have hRb : 0 < R - b := sub_pos.mpr hbR
  have hrew : ∀ θ : ℝ, eqStieltjes lam hl (circleMap 0 R θ) =
      ∫ t, (circleMap 0 R θ - (clampB b t : ℂ))⁻¹ ∂(qLaw hl : Measure ℝ) := fun θ =>
    integral_congr_ae ((q_band hl).mono fun t ht => by
      dsimp only; rw [clampB_eq_self ⟨by linarith [ht.1, band_inside hl], by linarith [ht.2, band_inside hl]⟩])
  simp_rw [hrew]
  exact continuous_of_dominated (bound := fun _ => (R - b)⁻¹)
    (fun θ => ((continuous_const.sub (Complex.continuous_ofReal.comp (clampB_continuous b))).inv₀
      fun t => circleMap_sub_clampB_ne hb.le hbR t θ).aestronglyMeasurable)
    (fun θ => ae_of_all _ fun t => by rw [norm_inv]; exact inv_anti₀ hRb (circleMap_sub_clampB_ge hb.le hbR t θ))
    (integrable_const _)
    (ae_of_all _ fun t => ((continuous_circleMap 0 R).sub continuous_const).inv₀
      fun θ => circleMap_sub_clampB_ne hb.le hbR t θ)

private theorem sq_second_four_terms {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (X : Fin M → ℝ) :
    (M : ℝ) ^ 2 * WallInverse.second hl X F =
      ((∑ i : Fin M, ∑ j : Fin M, F (X i) (X j)) -
       (M : ℝ) * ∑ i : Fin M, ∫ y, F (X i) y ∂(qLaw hl : Measure ℝ)) -
      ((M : ℝ) * ∑ j : Fin M, ∫ x, F x (X j) ∂(qLaw hl : Measure ℝ) -
       (M : ℝ) ^ 2 * ∫ x, ∫ y, F x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) := by
  have hMR : (0 : ℝ) < M := by positivity
  have houter : (∫ x, delta hl X (F x) ∂(qLaw hl : Measure ℝ)) =
      (M : ℝ)⁻¹ * ∑ j : Fin M, (∫ x, F x (X j) ∂(qLaw hl : Measure ℝ)) -
        ∫ x, ∫ y, F x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    unfold delta sample
    have hi_s : Integrable (fun x => (M : ℝ)⁻¹ * ∑ j : Fin M, F x (X j)) (qLaw hl : Measure ℝ) :=
      (on_q hl).int (continuous_const.mul (continuous_finset_sum _ fun j _ => cont_fst_of_uncurry hF (X j)))
    have hsum_int : (∫ x, ∑ j : Fin M, F x (X j) ∂(qLaw hl : Measure ℝ)) =
        ∑ j : Fin M, ∫ x, F x (X j) ∂(qLaw hl : Measure ℝ) :=
      integral_finset_sum _ fun j _ => (on_q hl).int (cont_fst_of_uncurry hF (X j))
    rw [integral_sub hi_s ((on_q hl).int (qLaw_marg_continuous hl hF)), integral_const_mul, hsum_int]
  change (M : ℝ) ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M, ((M : ℝ)⁻¹ * ∑ j : Fin M, F (X i) (X j) - ∫ y, F (X i) y ∂(qLaw hl : Measure ℝ)) -
      ∫ x, delta hl X (F x) ∂(qLaw hl : Measure ℝ)) = _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, houter]; field_simp [hMR.ne']

private def contourW (R : ℝ) (h : ℂ → ℂ) (θ : ℝ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * (deriv (circleMap 0 R) θ * h (circleMap 0 R θ))

private def clampedK (b R : ℝ) (t θ : ℝ) : ℂ :=
  (circleMap 0 R θ - (clampB b t : ℂ))⁻¹

private theorem contourW_continuous {R : ℝ} (hR0 : 0 < R) {h : ℂ → ℂ} (hh : ContinuousOn h (Metric.sphere 0 R)) :
    Continuous (contourW R h) := by
  unfold contourW; simp_rw [deriv_circleMap]
  exact continuous_const.mul (((continuous_circleMap 0 R).mul continuous_const).mul
    (hh.comp_continuous (continuous_circleMap 0 R) (circleMap_mem_sphere 0 hR0.le)))

private theorem clampedK_continuous {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R) :
    Continuous (Function.uncurry (clampedK b R)) :=
  (((continuous_circleMap 0 R).comp continuous_snd).sub
    (Complex.continuous_ofReal.comp ((clampB_continuous b).comp continuous_fst))).inv₀
    fun p => circleMap_sub_clampB_ne hb hbR p.1 p.2

private theorem clampedK_norm_le {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R) (t θ : ℝ) :
    ‖clampedK b R t θ‖ ≤ (R - b)⁻¹ := by
  unfold clampedK; rw [norm_inv]; exact inv_anti₀ (sub_pos.mpr hbR) (circleMap_sub_clampB_ge hb hbR t θ)

private theorem integral_sq_clamped_centered_res {lam R : ℝ} (hl : 0 < lam)
    (hbR : WallInverse.wall lam < R) {M : ℕ} (hM : 2 ≤ M) (θ : ℝ) :
    let b := WallInverse.wall lam
    let z := circleMap 0 R θ
    (∫ X : Fin M → ℝ, ((∑ i : Fin M, clampedK b R (X i) θ) - (M : ℂ) * eqStieltjes lam hl z) ^ 2
        ∂WallInverse.law lam M) =
      bgW2 lam M z z + (bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z) ^ 2 := by
  intro b z
  have hb : 0 < b := WallInverse.wall_pos hl
  have hR0 : 0 < R := hb.trans hbR
  have hMpos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) hM
  haveI := probability hl hM
  let μ := WallInverse.law lam M
  let cRes : (Fin M → ℝ) → ℂ := fun X => ∑ i : Fin M, clampedK b R (X i) θ
  have hz_not : z ∉ Complex.ofReal '' Icc (-b) b := sphere_subset_compl_wall_of_gt hbR (circleMap_mem_sphere 0 hR0.le θ)
  have hc1_c : Continuous cRes :=
    continuous_finset_sum _ fun i _ =>
      (cont_fst_of_uncurry (clampedK_continuous hb.le hbR) θ).comp (continuous_apply i)
  have hc1_bd : ∀ X : Fin M → ℝ, ‖cRes X‖ ≤ (M : ℝ) * (R - b)⁻¹ := fun X =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => clampedK_norm_le hb.le hbR (X i) θ).trans_eq (by simp))
  have hc1_int : Integrable cRes μ :=
    Integrable.of_bound hc1_c.aestronglyMeasurable ((M : ℝ) * (R - b)⁻¹) (ae_of_all _ hc1_bd)
  have hc2_int : Integrable (fun X => cRes X * cRes X) μ :=
    Integrable.of_bound (hc1_c.mul hc1_c).aestronglyMeasurable (((M : ℝ) * (R - b)⁻¹) ^ 2)
      (ae_of_all _ fun X => by
        rw [norm_mul, sq]
        exact mul_le_mul (hc1_bd X) (hc1_bd X) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hbR).le)))
  have hcRes_ae : cRes =ᵐ[μ] fun X => resolventSum X z :=
    (inside lam M).mono fun X hX => Finset.sum_congr rfl fun i _ => by
      dsimp only [clampedK, z]; rw [clampB_eq_self (abs_le.mp (hX i))]
  have hE1 : (∫ X, cRes X ∂μ) = bgW1 lam M z := by rw [bgW1_eq_ordered hl hMpos hz_not]; exact integral_congr_ae hcRes_ae
  have hE2 : (∫ X, cRes X * cRes X ∂μ) = bgW2 lam M z z + bgW1 lam M z * bgW1 lam M z := by
    have h := bgW2_eq_ordered hl hMpos hz_not hz_not; rw [← bgW1_eq_ordered hl hMpos hz_not] at h
    rw [integral_congr_ae (hcRes_ae.mono fun X hX => by rw [hX])]; linear_combination -h
  let c := (M : ℂ) * eqStieltjes lam hl z
  have hexp : ∀ X : Fin M → ℝ, (cRes X - c) ^ 2 = (cRes X * cRes X - (2 * c) * cRes X) + c ^ 2 := fun _ => by ring
  have hc21 : Integrable (fun X => cRes X * cRes X - (2 * c) * cRes X) μ := hc2_int.sub (hc1_int.const_mul (2 * c))
  change (∫ X, (cRes X - c) ^ 2 ∂μ) = _
  simp_rw [hexp]
  rw [integral_add hc21 (integrable_const _),
    integral_sub hc2_int (hc1_int.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul, hE1, hE2]
  dsimp only [c]; ring

private theorem sq_second_clampedCauchyChord_pt {lam R : ℝ} (hl : 0 < lam)
    (hbR : WallInverse.wall lam < R) {M : ℕ} (hMpos : 0 < M)
    {h : ℂ → ℂ} (hh : ContinuousOn h (Metric.sphere 0 R)) (X : Fin M → ℝ) :
    (M : ℝ) ^ 2 * WallInverse.second hl X (clampedCauchyChord (WallInverse.wall lam) R h) =
      (∫ θ, contourW R h θ *
        ((∑ i : Fin M, clampedK (WallInverse.wall lam) R (X i) θ) -
          (M : ℂ) * eqStieltjes lam hl (circleMap 0 R θ)) ^ 2
        ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))).re := by
  let b := WallInverse.wall lam
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  let g := contourW R h
  let φ := clampedK b R
  let cRes : ℝ → ℂ := fun θ => ∑ i : Fin M, φ (X i) θ
  have hb : 0 < b := WallInverse.wall_pos hl
  have hR0 : 0 < R := hb.trans hbR
  have hRb : 0 < R - b := sub_pos.mpr hbR
  haveI : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Mh, hMh⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hh
  let Cg := (2 * π)⁻¹ * (R * max 0 Mh)
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hg_c : Continuous g := contourW_continuous hR0 hh
  have hg_bd : ∀ θ : ℝ, ‖g θ‖ ≤ Cg := fun θ => by
    dsimp only [g, contourW, Cg]; rw [deriv_circleMap, norm_mul, norm_mul, norm_mul, norm_two_pi_I_inv,
      Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hMh _ (circleMap_mem_sphere 0 hR0.le θ)).trans (le_max_right 0 Mh)) hR0.le) (by positivity)
  have hφ_c : Continuous (Function.uncurry φ) := clampedK_continuous hb.le hbR
  have hφ_bd : ∀ t θ : ℝ, ‖φ t θ‖ ≤ (R - b)⁻¹ := clampedK_norm_le hb.le hbR
  have hqφ : ∀ θ : ℝ, (∫ t, φ t θ ∂(qLaw hl : Measure ℝ)) = eqStieltjes lam hl (circleMap 0 R θ) := fun θ =>
    integral_congr_ae ((q_band hl).mono fun t ht => by
      dsimp only [φ, clampedK]; rw [clampB_eq_self ⟨by linarith [ht.1, band_inside hl], by linarith [ht.2, band_inside hl]⟩])
  have hF_eq : ∀ x y : ℝ, clampedCauchyChord b R h x y = (∫ θ, g θ * (φ x θ * φ y θ) ∂ν).re := fun x y => by
    unfold clampedCauchyChord cauchyChord circleIntegral g contourW φ clampedK ν
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π), ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun θ => by simp only [smul_eq_mul]; ring)
  have hG_bd : ∀ θ : ℝ, ‖eqStieltjes lam hl (circleMap 0 R θ)‖ ≤ (R - b)⁻¹ := fun θ => by
    rw [← hqφ θ]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun t => hφ_bd t θ)).trans_eq (by rw [probReal_univ, mul_one])
  have hcRes_bd : ∀ θ : ℝ, ‖cRes θ‖ ≤ (M : ℝ) * (R - b)⁻¹ := fun θ =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hφ_bd (X i) θ).trans_eq (by simp))
  have hmul_bd : ∀ {α β : ℂ} {Ca Cb : ℝ}, 0 ≤ Ca → 0 ≤ Cb → ‖α‖ ≤ Ca → ‖β‖ ≤ Cb → ∀ θ, ‖g θ * (α * β)‖ ≤ Cg * (Ca * Cb) :=
    fun {α β Ca Cb} hCa hCb hα hβ θ => by
      calc ‖g θ * (α * β)‖ = ‖g θ‖ * (‖α‖ * ‖β‖) := by rw [norm_mul (a := g θ), norm_mul (a := α)]
        _ ≤ Cg * (Ca * Cb) := mul_le_mul (hg_bd θ) (mul_le_mul hα hβ (norm_nonneg _) hCa) (by positivity) hCg
  have hφ_c1 : ∀ x : ℝ, Continuous (fun θ : ℝ => φ x θ) := fun x => cont_snd_of_uncurry hφ_c x
  have hcRes_c : Continuous cRes := continuous_finset_sum _ fun i _ => hφ_c1 (X i)
  have hK_int : ∀ x y : ℝ, Integrable (fun θ => g θ * (φ x θ * φ y θ)) ν := fun x y =>
    Integrable.of_bound ((hg_c.mul ((hφ_c1 x).mul (hφ_c1 y))).aestronglyMeasurable) (Cg * ((R - b)⁻¹ * (R - b)⁻¹))
      (ae_of_all _ fun θ => hmul_bd (by positivity) (by positivity) (hφ_bd x θ) (hφ_bd y θ) θ)
  have hprod_1 : ∀ x : ℝ, Integrable (Function.uncurry fun y θ => g θ * (φ x θ * φ y θ)) ((qLaw hl : Measure ℝ).prod ν) := fun x =>
    Integrable.of_bound (((hg_c.comp continuous_snd).mul ((hφ_c.comp (continuous_const.prodMk continuous_snd)).mul hφ_c)).aestronglyMeasurable)
      (Cg * ((R - b)⁻¹ * (R - b)⁻¹)) (ae_of_all _ fun ⟨y, θ⟩ => hmul_bd (by positivity) (by positivity) (hφ_bd x θ) (hφ_bd y θ) θ)
  have hterm_y : ∀ x : ℝ, (∫ y, clampedCauchyChord b R h x y ∂(qLaw hl : Measure ℝ)) =
      (∫ θ, g θ * (φ x θ * eqStieltjes lam hl (circleMap 0 R θ)) ∂ν).re := fun x => by
    simp_rw [hF_eq]
    rw [show (∫ y, (∫ θ, g θ * (φ x θ * φ y θ) ∂ν).re ∂(qLaw hl : Measure ℝ)) =
        (∫ y, ∫ θ, g θ * (φ x θ * φ y θ) ∂ν ∂(qLaw hl : Measure ℝ)).re from Complex.reCLM.integral_comp_comm (hprod_1 x).integral_prod_left,
      integral_integral_swap (hprod_1 x)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp_rw [show ∀ y, g θ * (φ x θ * φ y θ) = (g θ * φ x θ) * φ y θ from fun _ => by ring, integral_const_mul, hqφ θ]; ring
  have hT1 : (∑ i : Fin M, ∑ j : Fin M, clampedCauchyChord b R h (X i) (X j)) = (∫ θ, g θ * (cRes θ * cRes θ) ∂ν).re := by
    simp_rw [hF_eq, ← Complex.re_sum, ← integral_finset_sum _ (fun j _ => hK_int _ (X j)),
      ← integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hK_int (X i) (X j)))]
    congr 1; refine integral_congr_ae (ae_of_all _ fun θ => by
      dsimp only [cRes]; rw [Finset.sum_mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum])
  have hT2 : (M : ℝ) * ∑ i : Fin M, ∫ y, clampedCauchyChord b R h (X i) y ∂(qLaw hl : Measure ℝ) =
      (∫ θ, (M : ℂ) * (g θ * (cRes θ * eqStieltjes lam hl (circleMap 0 R θ))) ∂ν).re := by
    simp_rw [hterm_y, ← Complex.re_sum]
    have hterm_int : ∀ i : Fin M, Integrable (fun θ => g θ * (φ (X i) θ * eqStieltjes lam hl (circleMap 0 R θ))) ν := fun i =>
      Integrable.of_bound ((hg_c.mul ((hφ_c1 (X i)).mul (eqStieltjes_circle_continuous hl hbR))).aestronglyMeasurable)
        (Cg * ((R - b)⁻¹ * (R - b)⁻¹)) (ae_of_all _ fun θ => hmul_bd (by positivity) (by positivity) (hφ_bd (X i) θ) (hG_bd θ) θ)
    rw [← Complex.re_ofReal_mul (M : ℝ), show ((M : ℝ) : ℂ) = (M : ℂ) by rfl,
      ← integral_finset_sum _ (fun i _ => hterm_int i), ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun θ => by
      dsimp only [cRes]; simp only [Finset.sum_mul, Finset.mul_sum])
  have hT3 : (M : ℝ) * ∑ j : Fin M, ∫ x, clampedCauchyChord b R h x (X j) ∂(qLaw hl : Measure ℝ) =
      (∫ θ, (M : ℂ) * (g θ * (cRes θ * eqStieltjes lam hl (circleMap 0 R θ))) ∂ν).re := by
    rw [← hT2]; congr 1; exact Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun x => by simp_rw [hF_eq, mul_comm (φ x _)])
  have hprod_2 : Integrable (Function.uncurry fun x θ => g θ * (φ x θ * eqStieltjes lam hl (circleMap 0 R θ))) ((qLaw hl : Measure ℝ).prod ν) :=
    Integrable.of_bound (((hg_c.comp continuous_snd).mul (hφ_c.mul ((eqStieltjes_circle_continuous hl hbR).comp continuous_snd))).aestronglyMeasurable)
      (Cg * ((R - b)⁻¹ * (R - b)⁻¹)) (ae_of_all _ fun ⟨x, θ⟩ => hmul_bd (by positivity) (by positivity) (hφ_bd x θ) (hG_bd θ) θ)
  have hT4 : (M : ℝ) ^ 2 * ∫ x, ∫ y, clampedCauchyChord b R h x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) =
      (∫ θ, (M : ℂ) ^ 2 * (g θ * (eqStieltjes lam hl (circleMap 0 R θ) ^ 2)) ∂ν).re := by
    simp_rw [hterm_y]
    rw [show (∫ x, (∫ θ, g θ * (φ x θ * eqStieltjes lam hl (circleMap 0 R θ)) ∂ν).re ∂(qLaw hl : Measure ℝ)) =
        (∫ x, ∫ θ, g θ * (φ x θ * eqStieltjes lam hl (circleMap 0 R θ)) ∂ν ∂(qLaw hl : Measure ℝ)).re from
        Complex.reCLM.integral_comp_comm hprod_2.integral_prod_left,
      integral_integral_swap hprod_2, ← Complex.re_ofReal_mul ((M : ℝ) ^ 2),
      show (((M : ℝ) ^ 2 : ℝ) : ℂ) = (M : ℂ) ^ 2 by push_cast; rfl, ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp_rw [show ∀ x, g θ * (φ x θ * eqStieltjes lam hl (circleMap 0 R θ)) = (g θ * eqStieltjes lam hl (circleMap 0 R θ)) * φ x θ from fun _ => by ring,
      integral_const_mul, hqφ θ]; ring
  have hi1 : Integrable (fun θ => g θ * (cRes θ * cRes θ)) ν :=
    Integrable.of_bound ((hg_c.mul (hcRes_c.mul hcRes_c)).aestronglyMeasurable)
      (Cg * (((M : ℝ) * (R - b)⁻¹) * ((M : ℝ) * (R - b)⁻¹)))
      (ae_of_all _ fun θ => hmul_bd (by positivity) (by positivity) (hcRes_bd θ) (hcRes_bd θ) θ)
  have hi2 : Integrable (fun θ => (M : ℂ) * (g θ * (cRes θ * eqStieltjes lam hl (circleMap 0 R θ)))) ν :=
    (Integrable.of_bound ((hg_c.mul (hcRes_c.mul (eqStieltjes_circle_continuous hl hbR))).aestronglyMeasurable)
      (Cg * (((M : ℝ) * (R - b)⁻¹) * (R - b)⁻¹))
      (ae_of_all _ fun θ => hmul_bd (by positivity) (by positivity) (hcRes_bd θ) (hG_bd θ) θ)).const_mul _
  have hi4 : Integrable (fun θ => (M : ℂ) ^ 2 * (g θ * eqStieltjes lam hl (circleMap 0 R θ) ^ 2)) ν :=
    (Integrable.of_bound ((hg_c.mul ((eqStieltjes_circle_continuous hl hbR).pow 2)).aestronglyMeasurable)
      (Cg * ((R - b)⁻¹ * (R - b)⁻¹)) (ae_of_all _ fun θ => by
        change ‖g θ * eqStieltjes lam hl (circleMap 0 R θ) ^ 2‖ ≤ _
        rw [sq]; exact hmul_bd (by positivity) (by positivity) (hG_bd θ) (hG_bd θ) θ)).const_mul _
  rw [sq_second_four_terms hl hMpos (clampedCauchyChord_continuous hb.le hbR hh) X, hT1, hT2, hT3, hT4,
    ← Complex.sub_re, ← Complex.sub_re, ← Complex.sub_re,
    ← integral_sub hi1 hi2, ← integral_sub hi2 hi4]
  have h12 : Integrable (fun θ => g θ * (cRes θ * cRes θ) - (M : ℂ) * (g θ * (cRes θ * eqStieltjes lam hl (circleMap 0 R θ)))) ν := hi1.sub hi2
  have h24 : Integrable (fun θ => (M : ℂ) * (g θ * (cRes θ * eqStieltjes lam hl (circleMap 0 R θ))) - (M : ℂ) ^ 2 * (g θ * eqStieltjes lam hl (circleMap 0 R θ) ^ 2)) ν := hi2.sub hi4
  rw [← integral_sub h12 h24]; congr 1; refine integral_congr_ae (ae_of_all _ fun θ => by dsimp only [cRes, g, φ]; ring)

/-- Exact finite-`M` single-contour Fubini identity on `WallInverse.law lam M`:
`M^2 * E[second (clampedCauchyChord b R h)] = Re((2πi)⁻¹ ∮_{|z|=R} h(z) (W_{2,M}(z,z) + (W_{1,M}(z) - M G_eq(z))^2) dz)`. -/
theorem ordered_sq_second_clampedCauchyChord_eq_contour {lam R : ℝ} (hl : 0 < lam)
    (hbR : WallInverse.wall lam < R) {M : ℕ} (hM : 2 ≤ M)
    {h : ℂ → ℂ} (hh : ContinuousOn h (Metric.sphere 0 R)) :
    (M : ℝ) ^ 2 * ∫ X, WallInverse.second hl X (clampedCauchyChord (WallInverse.wall lam) R h)
        ∂WallInverse.law lam M =
      ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, R),
        h z * (bgW2 lam M z z + (bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z) ^ 2)).re := by
  let b := WallInverse.wall lam
  have hb : 0 < b := WallInverse.wall_pos hl
  have hR0 : 0 < R := hb.trans hbR
  have hMpos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) hM
  haveI := probability hl hM
  let μ := WallInverse.law lam M
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  haveI : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Mh, hMh⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hh
  let Cg := (2 * π)⁻¹ * (R * max 0 Mh)
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  let Δ : (Fin M → ℝ) → ℝ → ℂ := fun X θ =>
    (∑ i : Fin M, clampedK b R (X i) θ) - (M : ℂ) * eqStieltjes lam hl (circleMap 0 R θ)
  have hΔ_bd : ∀ (X : Fin M → ℝ) (θ : ℝ), ‖Δ X θ‖ ≤ 2 * (M : ℝ) * (R - b)⁻¹ := fun X θ => by
    have hc : ‖∑ i : Fin M, clampedK b R (X i) θ‖ ≤ (M : ℝ) * (R - b)⁻¹ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => clampedK_norm_le hb.le hbR (X i) θ).trans_eq (by simp))
    have hG : ‖eqStieltjes lam hl (circleMap 0 R θ)‖ ≤ (R - b)⁻¹ := by
      have hqφ : (∫ t, clampedK b R t θ ∂(qLaw hl : Measure ℝ)) = eqStieltjes lam hl (circleMap 0 R θ) :=
        integral_congr_ae ((q_band hl).mono fun t ht => by
          dsimp only [clampedK]; rw [clampB_eq_self ⟨by linarith [ht.1, band_inside hl], by linarith [ht.2, band_inside hl]⟩])
      rw [← hqφ]
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun t => clampedK_norm_le hb.le hbR t θ)).trans_eq (by rw [probReal_univ, mul_one])
    calc ‖Δ X θ‖ ≤ ‖∑ i : Fin M, clampedK b R (X i) θ‖ + ‖(M : ℂ) * eqStieltjes lam hl (circleMap 0 R θ)‖ := norm_sub_le _ _
      _ ≤ (M : ℝ) * (R - b)⁻¹ + (M : ℝ) * (R - b)⁻¹ := by
          rw [norm_mul, Complex.norm_natCast]; exact add_le_add hc (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _))
      _ = 2 * (M : ℝ) * (R - b)⁻¹ := by ring
  have hΔ_joint : Continuous (fun p : (Fin M → ℝ) × ℝ => Δ p.1 p.2) :=
    (continuous_finset_sum _ fun i _ => (clampedK_continuous hb.le hbR).comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_const.mul ((eqStieltjes_circle_continuous hl hbR).comp continuous_snd))
  have hg_bd : ∀ θ : ℝ, ‖contourW R h θ‖ ≤ Cg := fun θ => by
    dsimp only [contourW, Cg]; rw [deriv_circleMap, norm_mul, norm_mul, norm_mul, norm_two_pi_I_inv,
      Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hR0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hMh _ (circleMap_mem_sphere 0 hR0.le θ)).trans (le_max_right 0 Mh)) hR0.le) (by positivity)
  have hprod_X : Integrable (Function.uncurry fun (X : Fin M → ℝ) (θ : ℝ) => contourW R h θ * (Δ X θ) ^ 2) (μ.prod ν) :=
    Integrable.of_bound ((((contourW_continuous hR0 hh).comp continuous_snd).mul (hΔ_joint.pow 2)).aestronglyMeasurable)
      (Cg * (2 * (M : ℝ) * (R - b)⁻¹) ^ 2) (ae_of_all _ fun ⟨X, θ⟩ => by
        change ‖contourW R h θ * (Δ X θ) ^ 2‖ ≤ _
        rw [norm_mul (a := contourW R h θ), norm_pow]
        exact mul_le_mul (hg_bd θ) (pow_le_pow_left₀ (norm_nonneg _) (hΔ_bd X θ) 2) (by positivity) hCg)
  have hpt : (∫ X, (M : ℝ) ^ 2 * WallInverse.second hl X (clampedCauchyChord b R h) ∂μ) =
      ∫ X, (∫ θ, contourW R h θ * (Δ X θ) ^ 2 ∂ν).re ∂μ :=
    integral_congr_ae (ae_of_all _ fun X => sq_second_clampedCauchyChord_pt hl hbR hMpos hh X)
  rw [← integral_const_mul, hpt,
    show (∫ X, (∫ θ, contourW R h θ * (Δ X θ) ^ 2 ∂ν).re ∂μ) =
        (∫ X, ∫ θ, contourW R h θ * (Δ X θ) ^ 2 ∂ν ∂μ).re from
      Complex.reCLM.integral_comp_comm hprod_X.integral_prod_left, integral_integral_swap hprod_X]
  refine congrArg Complex.re ?_
  change (∫ θ, ∫ X, contourW R h θ * (Δ X θ) ^ 2 ∂μ ∂ν) =
    (2 * π * I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), deriv (circleMap 0 R) θ •
      (h (circleMap 0 R θ) * (bgW2 lam M (circleMap 0 R θ) (circleMap 0 R θ) +
        (bgW1 lam M (circleMap 0 R θ) - (M : ℂ) * eqStieltjes lam hl (circleMap 0 R θ)) ^ 2))
  simp_rw [smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only
  rw [integral_const_mul, integral_sq_clamped_centered_res hl hbR hM θ]
  unfold contourW; ring

/-- Equilibrium-centering identification `W1Coeff (-1) z = eqStieltjes lam hl z` on `sphere 0 R` (`b < R`). -/
theorem W1Coeff_neg_one_eq_eqStieltjes (bey : BeyTheorem24) {lam R : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (hbR : WallInverse.wall lam < R)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) R) :
    (bgExpansionOfNative bg).W1Coeff (-1) z = eqStieltjes lam hl z := by
  let b := WallInverse.wall lam
  have hb : 0 < b := WallInverse.wall_pos hl
  have hRb : 0 < R - b := sub_pos.mpr hbR
  have hsep : ∀ t : ℝ, R - b ≤ ‖z - (clampB b t : ℂ)‖ := fun t => by
    have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
    have h1 : ‖(clampB b t : ℂ)‖ ≤ b := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr (clampB_mem hb.le t)
    linarith [norm_sub_norm_le z (clampB b t : ℂ)]
  have hne_z : ∀ t : ℝ, z - (clampB b t : ℂ) ≠ 0 := fun t h0 => by have := hsep t; rw [h0, norm_zero] at this; linarith
  have hz_not : z ∉ Complex.ofReal '' Icc (-b) b := sphere_subset_compl_wall_of_gt hbR hz
  have hfc_base : Continuous (fun t : ℝ => (z - (clampB b t : ℂ))⁻¹) :=
    (continuous_const.sub (Complex.continuous_ofReal.comp (clampB_continuous b))).inv₀ hne_z
  have hproj_bias : ∀ (L : ℂ →L[ℝ] ℝ), ‖L‖ ≤ 1 →
      Tendsto (fun M : ℕ => L ((M : ℂ)⁻¹ * bgW1 lam M z - eqStieltjes lam hl z)) atTop (𝓝 0) := fun L hL => by
    have hlip : Lip b ((R - b)⁻¹ ^ 2) (fun t => L (z - (clampB b t : ℂ))⁻¹) := fun x hx y hy => by
      have hx' := abs_le.mp hx; have hy' := abs_le.mp hy
      have hnex : z - (x : ℂ) ≠ 0 := by rw [← clampB_eq_self hx']; exact hne_z x
      have hney : z - (y : ℂ) ≠ 0 := by rw [← clampB_eq_self hy']; exact hne_z y
      have hid : (z - (x : ℂ))⁻¹ - (z - (y : ℂ))⁻¹ = ((x : ℂ) - (y : ℂ)) * ((z - (x : ℂ))⁻¹ * (z - (y : ℂ))⁻¹) := by
        field_simp [hnex, hney]; ring
      dsimp only; rw [clampB_eq_self hx', clampB_eq_self hy', ← map_sub, ← Real.norm_eq_abs]
      calc ‖L ((z - (x : ℂ))⁻¹ - (z - (y : ℂ))⁻¹)‖
          ≤ ‖L‖ * ‖(z - (x : ℂ))⁻¹ - (z - (y : ℂ))⁻¹‖ := L.le_opNorm _
        _ ≤ 1 * (|x - y| * ((R - b)⁻¹ * (R - b)⁻¹)) := by
            refine mul_le_mul hL ?_ (norm_nonneg _) zero_le_one
            rw [hid, norm_mul, norm_mul, norm_inv, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have hi1 : ‖z - (x : ℂ)‖⁻¹ ≤ (R - b)⁻¹ := by rw [← clampB_eq_self hx']; exact inv_anti₀ hRb (hsep x)
            have hi2 : ‖z - (y : ℂ)‖⁻¹ ≤ (R - b)⁻¹ := by rw [← clampB_eq_self hy']; exact inv_anti₀ hRb (hsep y)
            exact mul_le_mul_of_nonneg_left (mul_le_mul hi1 hi2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)) (abs_nonneg _)
        _ = (R - b)⁻¹ ^ 2 * |x - y| := by ring
    have hbias0 : Tendsto (fun M => WallInverse.bias hl M (fun t => L (z - (clampB b t : ℂ))⁻¹)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using (first_small hl bey).const_mul ((R - b)⁻¹ ^ 2))
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
      rw [Real.norm_eq_abs]; exact WallInverse.bias_le hl hM (L.continuous.comp hfc_base) (by positivity) hlip
    refine hbias0.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    haveI := probability hl hM
    have hMpos : 0 < M := by omega
    rw [bgW1_eq_ordered hl hMpos hz_not]
    have hres_int : Integrable (fun X : Fin M → ℝ => (M : ℂ)⁻¹ * resolventSum X z) (WallInverse.law lam M) := by
      have hc : Integrable (fun X : Fin M → ℝ => ∑ i : Fin M, (z - (clampB b (X i) : ℂ))⁻¹) (WallInverse.law lam M) :=
        Integrable.of_bound
          ((continuous_finset_sum Finset.univ fun i _ => hfc_base.comp (continuous_apply i)).aestronglyMeasurable)
          ((M : ℝ) * (R - b)⁻¹) (ae_of_all _ fun X => by
            calc ‖∑ i : Fin M, (z - (clampB b (X i) : ℂ))⁻¹‖
                ≤ ∑ i : Fin M, ‖(z - (clampB b (X i) : ℂ))⁻¹‖ := norm_sum_le _ _
              _ ≤ ∑ _i : Fin M, (R - b)⁻¹ := Finset.sum_le_sum fun i _ => by rw [norm_inv]; exact inv_anti₀ hRb (hsep (X i))
              _ = (M : ℝ) * (R - b)⁻¹ := by simp)
      exact (hc.congr ((inside lam M).mono fun X hX => Finset.sum_congr rfl fun i _ =>
        congrArg (fun u : ℝ => (z - (u : ℂ))⁻¹) (clampB_eq_self (abs_le.mp (hX i))))).const_mul _
    have hq_int : Integrable (fun t : ℝ => (z - (t : ℂ))⁻¹) (qLaw hl : Measure ℝ) :=
      (Integrable.of_bound hfc_base.aestronglyMeasurable (R - b)⁻¹
        (ae_of_all _ fun t => by rw [norm_inv]; exact inv_anti₀ hRb (hsep t))).congr
        ((q_band hl).mono fun t ht =>
          congrArg (fun u : ℝ => (z - (u : ℂ))⁻¹) (clampB_eq_self ⟨by linarith [ht.1, band_inside hl], by linarith [ht.2, band_inside hl]⟩))
    have hi_samp : Integrable (fun X : Fin M → ℝ => (M : ℝ)⁻¹ * ∑ i : Fin M, L (z - (clampB b (X i) : ℂ))⁻¹)
        (WallInverse.law lam M) :=
      wall_int hl hM (continuous_const.mul (continuous_finset_sum Finset.univ fun i _ =>
        (L.continuous.comp hfc_base).comp (continuous_apply i)))
    unfold WallInverse.bias delta sample
    rw [integral_sub hi_samp (integrable_const _), integral_const, probReal_univ, one_smul, map_sub]
    congr 1
    · rw [← integral_const_mul, ← L.integral_comp_comm hres_int]
      refine integral_congr_ae ((inside lam M).mono fun X hX => ?_)
      dsimp only
      rw [show ((M : ℂ)⁻¹ * resolventSum X z) = (M : ℝ)⁻¹ • resolventSum X z by
        rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast], map_smul, smul_eq_mul]
      congr 1; unfold resolventSum; rw [_root_.map_sum]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun u : ℝ => L (z - (u : ℂ))⁻¹) (clampB_eq_self (abs_le.mp (hX i)))
    · unfold eqStieltjes; rw [← L.integral_comp_comm hq_int]
      exact integral_congr_ae ((q_band hl).mono fun t ht => by
        dsimp only; rw [clampB_eq_self ⟨by linarith [ht.1, band_inside hl], by linarith [ht.2, band_inside hl]⟩])
  have hbre := hproj_bias Complex.reCLM (by simp [Complex.reCLM_norm])
  have hbim := hproj_bias Complex.imCLM (by simp [Complex.imCLM_norm])
  have hlim_eq : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * bgW1 lam M z) atTop (𝓝 (eqStieltjes lam hl z)) := by
    have hzero : Tendsto (fun M : ℕ => ((M : ℂ)⁻¹ * bgW1 lam M z - eqStieltjes lam hl z)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => ((Complex.reCLM ((M : ℂ)⁻¹ * bgW1 lam M z - eqStieltjes lam hl z) : ℝ) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp hbre
      have h2 : Tendsto (fun M : ℕ => I * ((Complex.imCLM ((M : ℂ)⁻¹ * bgW1 lam M z - eqStieltjes lam hl z) : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa [mul_zero] using ((Complex.continuous_ofReal.tendsto 0).comp hbim).const_mul I
      simpa only [add_zero] using (h1.add h2).congr fun M => by
        dsimp only [Complex.reCLM_apply, Complex.imCLM_apply]; rw [mul_comm I, Complex.re_add_im]
    simpa [add_zero] using (tendsto_const_nhds.add hzero).congr fun M => by ring
  have hlim_bg : Tendsto (fun M : ℕ => (M : ℂ)⁻¹ * bgW1 lam M z) atTop (𝓝 ((bgExpansionOfNative bg).W1Coeff (-1) z)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hbg := (bgExpansionOfNative bg).hW1_asymp (-1) le_rfl (Metric.sphere 0 R) (isCompact_sphere 0 R)
      (sphere_subset_compl_wall_of_gt hbR) (ε / 2) (half_pos hε)
    filter_upwards [hbg, eventually_ge_atTop 1] with M hMbg hM1
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := hMbg z hz
    have hIcc : Finset.Icc (-1 : ℤ) (-1) = {-1} := by decide
    rw [hIcc, Finset.sum_singleton, neg_neg, zpow_one, zpow_neg_one] at h1
    rw [dist_eq_norm, show (M : ℂ)⁻¹ * bgW1 lam M z - (bgExpansionOfNative bg).W1Coeff (-1) z =
        (M : ℂ)⁻¹ * (bgW1 lam M z - (M : ℂ) * (bgExpansionOfNative bg).W1Coeff (-1) z) by field_simp [hMc],
      norm_mul, norm_inv, Complex.norm_natCast]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  exact tendsto_nhds_unique hlim_bg hlim_eq

private theorem bgW2_diag_continuousOn_sphere {lam R : ℝ} (hl : 0 < lam)
    (hbR : WallInverse.wall lam < R) {M : ℕ} (hM : 0 < M) :
    ContinuousOn (fun z : ℂ => bgW2 lam M z z) (Metric.sphere 0 R) :=
  (bgW2_continuousOn_compact hl hM (isCompact_sphere 0 R) (isCompact_sphere 0 R)
    (sphere_subset_compl_wall_of_gt hbR) (sphere_subset_compl_wall_of_gt hbR)).comp
    (f := fun z : ℂ => (z, z)) ((continuous_id (X := ℂ)).prodMk continuous_id).continuousOn fun _ hz => ⟨hz, hz⟩

private theorem W2Coeff_diag_continuousOn_sphere {lam R : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (hbR : WallInverse.wall lam < R) :
    ContinuousOn (fun z : ℂ => (bgExpansionOfNative bg).W2Coeff 0 z z) (Metric.sphere 0 R) :=
  ((bgExpansionOfNative bg).W2Coeff_zero_continuousOn (isCompact_sphere 0 R) (isCompact_sphere 0 R)
    (sphere_subset_compl_wall_of_gt hbR) (sphere_subset_compl_wall_of_gt hbR)).comp
    (f := fun z : ℂ => (z, z)) ((continuous_id (X := ℂ)).prodMk continuous_id).continuousOn fun _ hz => ⟨hz, hz⟩

/-- Uniform convergence `M^2 * E[second (clampedCauchyChord b R h)] → bgHandleContour bg R h`. -/
theorem ordered_sq_second_clampedCauchyChord_tendsto (bey : BeyTheorem24) {lam R : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (hbR : WallInverse.wall lam < R)
    {h : ℂ → ℂ} (hh : ContinuousOn h (Metric.sphere 0 R)) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ 2 *
        ∫ X, WallInverse.second hl X (clampedCauchyChord (WallInverse.wall lam) R h)
          ∂WallInverse.law lam M)
      atTop (𝓝 (bgHandleContour bg R h)) := by
  have hR0 : 0 < R := (WallInverse.wall_pos hl).trans hbR
  have hpi : 0 < π := Real.pi_pos
  let e := bgExpansionOfNative bg
  obtain ⟨Mh, hMh⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hh
  let B := max 1 Mh
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hGc : ContinuousOn (eqStieltjes lam hl) (Metric.sphere 0 R) :=
    (e.W1Coeff_neg_one_continuousOn (isCompact_sphere 0 R) (sphere_subset_compl_wall_of_gt hbR)).congr
      fun z hz => (W1Coeff_neg_one_eq_eqStieltjes bey bg hbR hz).symm
  have hci2 : CircleIntegrable (fun z => h z * e.W2Coeff 0 z z) 0 R :=
    ContinuousOn.circleIntegrable hR0.le (hh.mul (W2Coeff_diag_continuousOn_sphere bg hbR))
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ := min 1 (ε / (4 * R * B))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hbg2 := e.hW2_asymp 0 le_rfl (Metric.sphere 0 R) (Metric.sphere 0 R) (isCompact_sphere 0 R) (isCompact_sphere 0 R)
    (sphere_subset_compl_wall_of_gt hbR) (sphere_subset_compl_wall_of_gt hbR) δ hδ
  have hbg1 := e.hW1_asymp 0 (by omega) (Metric.sphere 0 R) (isCompact_sphere 0 R)
    (sphere_subset_compl_wall_of_gt hbR) δ hδ
  filter_upwards [hbg2, hbg1, eventually_ge_atTop (2 : ℕ)] with M hM2 hM1 hM
  have hMpos : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) hM
  rw [ordered_sq_second_clampedCauchyChord_eq_contour hl hbR hM hh]
  unfold bgHandleContour; rw [Real.dist_eq, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  have hW1c : ContinuousOn (bgW1 lam M) (Metric.sphere 0 R) :=
    bgW1_continuousOn_compact hl hMpos (isCompact_sphere 0 R) (sphere_subset_compl_wall_of_gt hbR)
  have hci1 : CircleIntegrable (fun z => h z * (bgW2 lam M z z + (bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z) ^ 2)) 0 R :=
    ContinuousOn.circleIntegrable hR0.le (hh.mul ((bgW2_diag_continuousOn_sphere hl hbR hMpos).add
      ((hW1c.sub (continuousOn_const.mul hGc)).pow 2)))
  rw [← circleIntegral.integral_sub hci1 hci2, norm_mul, norm_two_pi_I_inv]
  have hbd : ‖∮ z in C(0, R), (h z * (bgW2 lam M z z + (bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z) ^ 2) -
      h z * e.W2Coeff 0 z z)‖ ≤ 2 * π * R * (B * (2 * δ)) := by
    have h1 := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := R)
      (f := fun z => h z * (bgW2 lam M z z + (bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z) ^ 2) - h z * e.W2Coeff 0 z z)
      (C := B * (2 * δ)) hR0.le fun z hz => by
        have hzs : z ∈ Metric.sphere (0 : ℂ) R := by simpa [abs_of_pos hR0] using hz
        have h2 : ‖bgW2 lam M z z - e.W2Coeff 0 z z‖ ≤ δ := by
          have := hM2 z hzs z hzs
          have hIcc2 : Finset.Icc (0 : ℤ) 0 = {0} := by decide
          rw [hIcc2, Finset.sum_singleton, neg_zero, zpow_zero, zpow_zero, one_mul, one_mul] at this
          exact this
        have h1' : ‖bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z‖ ≤ δ := by
          have := hM1 z hzs
          have hIcc1 : Finset.Icc (-1 : ℤ) 0 = {-1, 0} := by decide
          rw [hIcc1, zpow_zero, one_mul] at this
          have hsum1 : ∑ k ∈ ({-1, 0} : Finset ℤ), (M : ℂ) ^ (-k) * bgBetaTerm 1 k 2 (fun g l => e.calW1 g l z) =
              (M : ℂ) * eqStieltjes lam hl z := by
            simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Int.reduceNeg, Int.reduceEq, not_false_eq_true]
            change (M : ℂ) ^ (1 : ℤ) * e.W1Coeff (-1) z + (M : ℂ) ^ (-(0 : ℤ)) * e.W1Coeff 0 z = _
            rw [e.W1Coeff_zero_eq_zero, mul_zero, add_zero, zpow_one, W1Coeff_neg_one_eq_eqStieltjes bey bg hbR hzs]
          rwa [hsum1] at this
        have hsq1 : ‖(bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z) ^ 2‖ ≤ δ := by
          rw [norm_pow]; have hδ1 : δ ≤ 1 := min_le_left _ _; nlinarith [norm_nonneg (bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z)]
        dsimp only
        rw [show h z * (bgW2 lam M z z + (bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z) ^ 2) - h z * e.W2Coeff 0 z z =
            h z * ((bgW2 lam M z z - e.W2Coeff 0 z z) + (bgW1 lam M z - (M : ℂ) * eqStieltjes lam hl z) ^ 2) by ring, norm_mul]
        exact mul_le_mul ((hMh z hzs).trans (le_max_right 1 Mh))
          ((norm_add_le _ _).trans (add_le_add h2 hsq1 |>.trans_eq (by ring))) (norm_nonneg _) hB.le
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  calc (2 * π)⁻¹ * ‖∮ z in C(0, R), _‖
      ≤ (2 * π)⁻¹ * (2 * π * R * (B * (2 * δ))) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 2 * R * B * δ := by field_simp [hpi.ne']
    _ ≤ 2 * R * B * (ε / (4 * R * B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ε / 2 := by field_simp [hR0.ne', hB.ne']; ring
    _ < ε := half_lt_self hε

private theorem circleIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun w => ∑ i ∈ s, f i w) c R := by
  induction s using Finset.induction_on with
  | empty => simp [circleIntegrable_const]
  | @insert a s ha ih =>
    have h1 : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w :=
      funext fun w => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem circleIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ w in C(c, R), ∑ i ∈ s, f i w) = ∑ i ∈ s, ∮ w in C(c, R), f i w := by
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [circleIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (circleIntegrable_finset_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem real_sym_cauchy_taylor_approx {R R' : ℝ} (hR0 : 0 < R) (hRR' : R < R')
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R'))
    (hconj : ∀ z ∈ Metric.closedBall (0 : ℂ) R, h (starRingEnd ℂ z) = starRingEnd ℂ (h z)) :
    ∃ (P : ℕ → Polynomial ℝ) (err : ℕ → ℝ),
      (∀ N, 0 ≤ err N) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ N : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖(P N |>.map Complex.ofRealHom).eval z - h z‖ ≤ err N := by
  have hpi : 0 < π := Real.pi_pos
  let R₁ := (R + R') / 2
  have hRR₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁R' : R₁ < R' := by dsimp only [R₁]; linarith
  have hR₁0 : 0 < R₁ := hR0.trans hRR₁
  have hcl₁ : Metric.closedBall (0 : ℂ) R₁ ⊆ Metric.ball 0 R' := Metric.closedBall_subset_ball hR₁R'
  have hh₁ : DifferentiableOn ℂ h (Metric.closedBall 0 R₁) := hh.mono hcl₁
  obtain ⟨Mh₁, hMh₁⟩ := (isCompact_sphere (0 : ℂ) R₁).exists_bound_of_continuousOn (hh₁.continuousOn.mono Metric.sphere_subset_closedBall)
  let B₁ := max 0 Mh₁
  have hB₁ : 0 ≤ B₁ := le_max_left _ _
  let c : ℕ → ℂ := fun k => (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, R₁), h w * (w ^ (k + 1))⁻¹
  let Q : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, c k * z ^ k
  let P : ℕ → Polynomial ℝ := fun N => ∑ k ∈ Finset.range N, Polynomial.C (c k).re * Polynomial.X ^ k
  let err : ℕ → ℝ := fun N => R₁ * B₁ / (R₁ - R) * (R / R₁) ^ N
  have hP_eval : ∀ N z, (P N |>.map Complex.ofRealHom).eval z = (Q N z + starRingEnd ℂ (Q N (starRingEnd ℂ z))) / 2 := fun N z => by
    dsimp only [P, Q]
    rw [Polynomial.map_sum, Polynomial.eval_finset_sum, _root_.map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow,
      Complex.ofRealHom_eq_coe, Complex.conj_conj]
    rw [show ((c k).re : ℂ) = (c k + starRingEnd ℂ (c k)) / 2 by rw [Complex.add_conj]; push_cast; ring]; ring
  have hQ_err : ∀ N : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖h z - Q N z‖ ≤ err N := fun N z hz => by
    have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
    have hCz := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (by rw [Metric.mem_ball, dist_zero_right]; exact hz_norm.trans_lt hRR₁) hh₁.continuousOn
      (fun w hw => hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hcl₁ (Metric.ball_subset_closedBall hw.1))))
    have hCz' : h z = (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, R₁), h w * (w - z)⁻¹ := by simpa [smul_eq_mul, mul_comm (h _)] using hCz.symm
    have hcont_k : ∀ k : ℕ, ContinuousOn (fun w : ℂ => h w * (w ^ (k + 1))⁻¹ * z ^ k) (Metric.sphere 0 R₁) := fun k =>
      ((hh₁.continuousOn.mono Metric.sphere_subset_closedBall).mul
        ((continuousOn_id.pow (k + 1)).inv₀ fun w hw h0 => by
          dsimp only [id_eq] at h0
          have hwR : ‖w‖ = R₁ := by simpa [Metric.mem_sphere] using hw
          exact pow_ne_zero (k + 1) (by intro h; rw [h, norm_zero] at hwR; linarith) h0)).mul continuousOn_const
    have hci_k : ∀ k : ℕ, CircleIntegrable (fun w => h w * (w ^ (k + 1))⁻¹ * z ^ k) 0 R₁ := fun k =>
      (hcont_k k).circleIntegrable hR₁0.le
    have hci_sum : CircleIntegrable (fun w => ∑ k ∈ Finset.range N, h w * (w ^ (k + 1))⁻¹ * z ^ k) 0 R₁ :=
      (continuousOn_finset_sum _ fun k _ => hcont_k k).circleIntegrable hR₁0.le
    have hci_z : CircleIntegrable (fun w => h w * (w - z)⁻¹) 0 R₁ :=
      ContinuousOn.circleIntegrable hR₁0.le ((hh₁.continuousOn.mono Metric.sphere_subset_closedBall).mul
        ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => by
          dsimp only [id_eq] at h0
          have hwR : ‖w‖ = R₁ := by simpa [Metric.mem_sphere] using hw
          have htri := norm_sub_norm_le w z; rw [h0, norm_zero] at htri; linarith))
    have hQ_int : Q N z = (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, R₁), ∑ k ∈ Finset.range N, h w * (w ^ (k + 1))⁻¹ * z ^ k := by
      dsimp only [Q, c]; rw [circleIntegral_finset_sum _ (fun k _ => hci_k k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (fun w => h w * (w ^ (k + 1))⁻¹ * z ^ k) = fun w => z ^ k * (h w * (w ^ (k + 1))⁻¹) from funext fun _ => by ring,
        circleIntegral.integral_const_mul]; ring
    rw [hCz', hQ_int, ← mul_sub, ← circleIntegral.integral_sub hci_z hci_sum, norm_mul, norm_two_pi_I_inv]
    have hci_bd : ‖∮ w in C(0, R₁), (h w * (w - z)⁻¹ - ∑ k ∈ Finset.range N, h w * (w ^ (k + 1))⁻¹ * z ^ k)‖ ≤
        2 * π * R₁ * (B₁ * (R / R₁) ^ N / (R₁ - R)) := by
      have h1 := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := R₁)
        (f := fun w => h w * (w - z)⁻¹ - ∑ k ∈ Finset.range N, h w * (w ^ (k + 1))⁻¹ * z ^ k)
        (C := B₁ * (R / R₁) ^ N / (R₁ - R)) hR₁0.le fun w hw => by
          dsimp only
          have hws : w ∈ Metric.sphere (0 : ℂ) R₁ := by simpa [abs_of_pos hR₁0] using hw
          have hwR : ‖w‖ = R₁ := by simpa [Metric.mem_sphere] using hws
          have hwn : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hwR; linarith
          have hwz : w - z ≠ 0 := fun h0 => by have htri := norm_sub_norm_le w z; rw [h0, norm_zero] at htri; linarith
          have hgeom : (w - z)⁻¹ - ∑ k ∈ Finset.range N, (w ^ (k + 1))⁻¹ * z ^ k = (z / w) ^ N * (w - z)⁻¹ := by
            have hzw : z - w ≠ 0 := fun h0 => hwz (by linear_combination -h0)
            have hzw1 : z / w - 1 ≠ 0 := fun h0 => hzw (by field_simp [hwn] at h0; linear_combination h0)
            have hsum := geom_sum_eq (x := z / w) (fun h1 => hzw1 (by rw [h1, _root_.sub_self])) N
            have hrew : ∑ k ∈ Finset.range N, (w ^ (k + 1))⁻¹ * z ^ k = w⁻¹ * ∑ k ∈ Finset.range N, (z / w) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [div_pow, pow_succ']; field_simp [hwn]
            rw [hrew, hsum, show z / w - 1 = (z - w) / w by field_simp [hwn], div_pow]
            field_simp [hwn, hwz, hzw]; ring
          rw [show h w * (w - z)⁻¹ - ∑ k ∈ Finset.range N, h w * (w ^ (k + 1))⁻¹ * z ^ k = h w * ((z / w) ^ N * (w - z)⁻¹) by
            rw [← hgeom, mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring,
            norm_mul, norm_mul, norm_pow, norm_div, norm_inv, hwR]
          calc ‖h w‖ * ((‖z‖ / R₁) ^ N * ‖w - z‖⁻¹)
              ≤ B₁ * ((R / R₁) ^ N * (R₁ - R)⁻¹) :=
                mul_le_mul ((hMh₁ w hws).trans (le_max_right 0 Mh₁))
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz_norm hR₁0.le) N)
                    (inv_anti₀ (by linarith) (by linarith [norm_sub_norm_le w z])) (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
                  (by positivity) hB₁
            _ = B₁ * (R / R₁) ^ N / (R₁ - R) := by ring
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    calc (2 * π)⁻¹ * ‖∮ w in C(0, R₁), _‖
        ≤ (2 * π)⁻¹ * (2 * π * R₁ * (B₁ * (R / R₁) ^ N / (R₁ - R))) := mul_le_mul_of_nonneg_left hci_bd (by positivity)
      _ = err N := by dsimp only [err]; field_simp [hpi.ne']
  refine ⟨P, err, fun N => by dsimp only [err]; exact mul_nonneg (div_nonneg (mul_nonneg hR₁0.le hB₁) (by linarith)) (pow_nonneg (by positivity) N),
    by simpa [err, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hR₁0).mpr hRR₁)).const_mul (R₁ * B₁ / (R₁ - R)),
    fun N z hz => ?_⟩
  rw [hP_eval N z]
  have hcz : starRingEnd ℂ z ∈ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall] using hz
  rw [show (Q N z + starRingEnd ℂ (Q N (starRingEnd ℂ z))) / 2 - h z =
      ((Q N z - h z) + starRingEnd ℂ (Q N (starRingEnd ℂ z) - h (starRingEnd ℂ z))) / 2 by
    rw [map_sub, hconj z hz, Complex.conj_conj]; ring, norm_div, Complex.norm_ofNat]
  have h1 : ‖Q N z - h z‖ ≤ err N := by rw [norm_sub_rev]; exact hQ_err N z hz
  have h2 : ‖starRingEnd ℂ (Q N (starRingEnd ℂ z) - h (starRingEnd ℂ z))‖ ≤ err N := by
    rw [Complex.norm_conj, norm_sub_rev]; exact hQ_err N (starRingEnd ℂ z) hcz
  linarith [norm_add_le (Q N z - h z) (starRingEnd ℂ (Q N (starRingEnd ℂ z) - h (starRingEnd ℂ z)))]

private theorem bgHandleContour_poly (bey : BeyTheorem24) {lam R : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (hbR : WallInverse.wall lam < R) (P : Polynomial ℝ) :
    bgHandleContour bg R (fun z => (P.map Complex.ofRealHom).eval z) =
      endpointContraction (bohrRawRadius lam) (fun t : ℝ => P.eval t) := by
  let b := WallInverse.wall lam
  have hb : 0 < b := WallInverse.wall_pos hl
  let Pℂ : ℂ → ℂ := fun z => (P.map Complex.ofRealHom).eval z
  have hPdiff : Differentiable ℂ Pℂ := (P.map Complex.ofRealHom).differentiable
  have hch_eq : ∀ x ∈ Icc (-b) b, ∀ y ∈ Icc (-b) b,
      clampedCauchyChord b R Pℂ x y = WallInverse.chord (fun t => P.eval t) x y := fun x hx y hy => by
    rw [clampedCauchyChord_eq_cauchyChord hx hy,
      cauchyChord_eq_chord hb hbR (lt_add_one R) hPdiff.differentiableOn hx hy]
    congr 1; funext t; dsimp only [Pℂ]; rw [poly_map_ofReal_eval_ofReal, Complex.ofReal_re]
  have h1 := ordered_sq_second_clampedCauchyChord_tendsto bey bg hbR hPdiff.continuous.continuousOn
  have h2 := ordered_second_chord_poly_tendsto bey hl P
  have hev : ∀ᶠ M : ℕ in atTop,
      (M : ℝ) ^ 2 * ∫ X, WallInverse.second hl X (clampedCauchyChord b R Pℂ) ∂WallInverse.law lam M =
      (M : ℝ) ^ 2 * ∫ X, WallInverse.second hl X (WallInverse.chord (fun t => P.eval t)) ∂WallInverse.law lam M := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    congr 1; refine integral_congr_ae ((inside lam M).mono fun X hX => ?_)
    have hdel : ∀ x ∈ Icc (-b) b, delta hl X (clampedCauchyChord b R Pℂ x) = delta hl X (WallInverse.chord (fun t => P.eval t) x) := fun x hx => by
      unfold delta sample
      exact congrArg₂ (· - ·)
        (congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => hch_eq x hx (X j) (abs_le.mp (hX j))))
        (integral_congr_ae ((q_band hl).mono fun y hy => hch_eq x hx y ⟨by linarith [hy.1, band_inside hl], by linarith [hy.2, band_inside hl]⟩))
    unfold WallInverse.second delta sample
    exact congrArg₂ (· - ·)
      (congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => hdel (X i) (abs_le.mp (hX i))))
      (integral_congr_ae ((q_band hl).mono fun x hx => hdel x ⟨by linarith [hx.1, band_inside hl], by linarith [hx.2, band_inside hl]⟩))
  exact tendsto_nhds_unique (h1.congr' hev) h2

/-- **Exact Single-Contour Endpoint Contraction for All Real-Symmetric Holomorphic Functions:**
`bgHandleContour bg R h = endpointContraction a (fun t => (h t).re)`. -/
theorem bgHandleContour_eq_endpointContraction (bey : BeyTheorem24) {lam R R' : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (hbR : WallInverse.wall lam < R) (hRR' : R < R')
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R'))
    (hconj : ∀ z ∈ Metric.closedBall (0 : ℂ) R, h (starRingEnd ℂ z) = starRingEnd ℂ (h z)) :
    bgHandleContour bg R h = endpointContraction (bohrRawRadius lam) (fun t : ℝ => (h (t : ℂ)).re) := by
  let a := bohrRawRadius lam
  let b := WallInverse.wall lam
  have hb : 0 < b := WallInverse.wall_pos hl
  have hR0 : 0 < R := hb.trans hbR
  have hpi : 0 < π := Real.pi_pos
  obtain ⟨P, err, herr0, hpow0, hP_err⟩ := real_sym_cauchy_taylor_approx hR0 hRR' hh hconj
  have hLHS : Tendsto (fun N : ℕ => bgHandleContour bg R (fun z => (P N |>.map Complex.ofRealHom).eval z)) atTop (𝓝 (bgHandleContour bg R h)) := by
    let e := bgExpansionOfNative bg
    have hW2c : ContinuousOn (fun z => e.W2Coeff 0 z z) (Metric.sphere 0 R) := W2Coeff_diag_continuousOn_sphere bg hbR
    obtain ⟨MW, hMW⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hW2c
    let BW := max 0 MW
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa [mul_zero] using hpow0.const_mul (R * BW)))
    unfold bgHandleContour; rw [Real.norm_eq_abs, ← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hciP : CircleIntegrable (fun z => (P N |>.map Complex.ofRealHom).eval z * e.W2Coeff 0 z z) 0 R :=
      ContinuousOn.circleIntegrable hR0.le ((P N |>.map Complex.ofRealHom).continuous.continuousOn.mul hW2c)
    have hciH : CircleIntegrable (fun z => h z * e.W2Coeff 0 z z) 0 R :=
      ContinuousOn.circleIntegrable hR0.le ((hh.continuousOn.mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hRR'))).mul hW2c)
    rw [← circleIntegral.integral_sub hciP hciH, norm_mul, norm_two_pi_I_inv]
    have hbd : ‖∮ z in C(0, R), ((P N |>.map Complex.ofRealHom).eval z * e.W2Coeff 0 z z - h z * e.W2Coeff 0 z z)‖ ≤
        2 * π * R * (err N * BW) := by
      have h1 := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := R)
        (f := fun z => (P N |>.map Complex.ofRealHom).eval z * e.W2Coeff 0 z z - h z * e.W2Coeff 0 z z)
        (C := err N * BW) hR0.le fun z hz => by
          dsimp only; have hzs : z ∈ Metric.sphere (0 : ℂ) R := by simpa [abs_of_pos hR0] using hz
          rw [← sub_mul, norm_mul]
          exact mul_le_mul (hP_err N z (Metric.sphere_subset_closedBall hzs)) ((hMW z hzs).trans (le_max_right 0 MW)) (norm_nonneg _) (herr0 N)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    calc (2 * π)⁻¹ * ‖∮ z in C(0, R), _‖
        ≤ (2 * π)⁻¹ * (2 * π * R * (err N * BW)) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = R * BW * err N := by field_simp [hpi.ne']
  have hval_lim : ∀ t ∈ Icc (-b) b, Tendsto (fun N : ℕ => (P N).eval t) atTop (𝓝 (h (t : ℂ)).re) := fun t ht => by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hpow0)
    rw [Real.norm_eq_abs, ← Complex.ofReal_re ((P N).eval t), ← poly_map_ofReal_eval_ofReal, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hP_err N (t : ℂ) (by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr ht).trans hbR.le))
  have hderiv_lim : ∀ t ∈ Icc (-b) b,
      Tendsto (fun N : ℕ => deriv (fun s => (P N).eval s) t) atTop (𝓝 (deriv (fun s : ℝ => (h (s : ℂ)).re) t)) := fun t ht => by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa [mul_zero] using hpow0.const_mul (R / (R - b) ^ 2)))
    let diffN : ℂ → ℂ := fun z => (P N |>.map Complex.ofRealHom).eval z - h z
    have hdiffN : DifferentiableOn ℂ diffN (Metric.ball 0 R') :=
      ((P N |>.map Complex.ofRealHom).differentiable.differentiableOn).sub hh
    have hch_diag : cauchyChord R diffN t t = deriv (fun s => (P N).eval s) t - deriv (fun s : ℝ => (h (s : ℂ)).re) t := by
      rw [cauchyChord_eq_chord hb hbR hRR' hdiffN ht ht]
      unfold WallInverse.chord WallInverse.line seg
      simp_rw [show ∀ s : ℝ, (1 - s) * t + s * t = t from fun _ => by ring,
        integral_const, Measure.real, restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      rw [show (fun u : ℝ => (diffN (u : ℂ)).re) = fun u => (P N).eval u - (h (u : ℂ)).re from funext fun u => by
        dsimp only [diffN]; rw [Complex.sub_re, poly_map_ofReal_eval_ofReal, Complex.ofReal_re] ]
      have hd_h : DifferentiableAt ℝ (fun u : ℝ => (h (u : ℂ)).re) t :=
        Complex.reCLM.differentiableAt.comp t (((hh.differentiableAt (Metric.isOpen_ball.mem_nhds (by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr ht).trans_lt (hbR.trans hRR')))).restrictScalars ℝ).comp t Complex.ofRealCLM.differentiableAt)
      exact deriv_sub (P N).differentiableAt hd_h
    rw [Real.norm_eq_abs, ← hch_diag]
    exact (cauchyChord_norm_le hb.le hbR (herr0 N)
      (fun z hz => hP_err N z (Metric.sphere_subset_closedBall hz)) ht ht).trans_eq (by ring)
  have hRHS : Tendsto (fun N : ℕ => endpointContraction a (fun t => (P N).eval t)) atTop (𝓝 (endpointContraction a (fun t => (h (t : ℂ)).re))) := by
    have ha_mem : a ∈ Icc (-b) b := ⟨by linarith [band_inside hl, radius_pos hl], (band_inside hl).le⟩
    have hna_mem : -a ∈ Icc (-b) b := ⟨by linarith [band_inside hl], by linarith [band_inside hl, radius_pos hl]⟩
    unfold endpointContraction
    exact ((((hderiv_lim a ha_mem).add (hderiv_lim (-a) hna_mem)).sub (((hval_lim a ha_mem).sub (hval_lim (-a) hna_mem)).div_const a)).div_const 16)
  exact tendsto_nhds_unique (hLHS.congr fun N => bgHandleContour_poly bey bg hbR (P N)) hRHS

end SingleContourHandleLimit

/-! ### Section 5: Fixed-`ℓ` Ward Handle Identity on Weighted Polynomials -/

section FixedEllHandleIdentity

/-- **Fixed-`ℓ` Ward Handle Identity on Every Weighted Polynomial (`W_p(x) = (a^2 - x^2)^10000 p(x)`):**
`rh.meanCoeff 1 (W_p) = endpointContraction a (arcs(W_p) / H)`. -/
theorem rh_meanCoeff_one_eq_endpointContraction (bey : BeyTheorem24) {lam : ℝ} {hl : 0 < lam}
    (bg : BGProp11Input lam hl) (rh : WeightedRHFixedEllExpansion lam hl) (p : Polynomial ℝ) :
    let a := bohrRawRadius lam
    let f := weightedEdgePoly a p
    rh.meanCoeff 1 f =
      endpointContraction a (fun t : ℝ => WallInverse.arcs lam f t / bohrRawQProfile lam t) := by
  intro a f
  let P : Polynomial ℝ := (Polynomial.C (a ^ 2) - Polynomial.X ^ 2) ^ edgeWeightExponent * p
  have hfP : f = fun t => P.eval t := funext fun t => by
    dsimp only [f, P, weightedEdgePoly, weightedEdge]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hf5 : ContDiff ℝ 5 f := by rw [hfP]; simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) 5
  have hf4 : ContDiff ℝ 4 f := hf5.of_le (by norm_num)
  let b := WallInverse.wall lam
  let R := handleContourRadius lam
  let R' := (R + a * Real.cosh (lam / 2)) / 2
  have ⟨hbR, hRroot⟩ := handleContourRadius_bounds hl
  have hRR' : R < R' := by dsimp only [R']; linarith
  have hR'root : R' < a * Real.cosh (lam / 2) := by dsimp only [R']; linarith
  have hward : Tendsto (fun M : ℕ => (M : ℝ) ^ 2 * WallInverse.bias hl M f) atTop
      (𝓝 (endpointContraction a (fun t => WallInverse.arcs lam f t / bohrRawQProfile lam t))) := by
    have h1 := ordered_sq_error_sub_clampedCauchyChord_tendsto_zero bey hl P
    have hdiff_R' : DifferentiableOn ℂ (analyticLiftComplex lam P) (Metric.ball 0 R') :=
      (analyticLiftComplex_differentiableOn hl P).mono (Metric.ball_subset_ball hR'root.le)
    have h2 := ordered_sq_second_clampedCauchyChord_tendsto bey bg hbR
      (hdiff_R'.continuousOn.mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hRR')))
    have h3 := ordered_sq_bias_defect_tendsto_zero bey hl hf5
    rw [bgHandleContour_eq_endpointContraction bey bg hbR hRR' hdiff_R' (fun z _ => analyticLiftComplex_conj hl P z)] at h2
    have hcongr_ep : endpointContraction a (fun t => (analyticLiftComplex lam P (t : ℂ)).re) =
        endpointContraction a (fun t => WallInverse.arcs lam f t / bohrRawQProfile lam t) :=
      congrArg (endpointContraction a) (funext fun t => by rw [analyticLiftComplex_ofReal hl P t, Complex.ofReal_re, ← hfP])
    rw [hcongr_ep] at h2
    refine (by simpa [_root_.zero_add, sub_zero] using (h1.add h2).sub h3 :
      Tendsto (fun M : ℕ => ((M : ℝ) ^ 2 * (WallInverse.error hl M (WallInverse.lift lam (fun t => P.eval t)) -
        ∫ X, WallInverse.second hl X (clampedCauchyChord b R (analyticLiftComplex lam P)) ∂WallInverse.law lam M) +
        (M : ℝ) ^ 2 * ∫ X, WallInverse.second hl X (clampedCauchyChord b R (analyticLiftComplex lam P)) ∂WallInverse.law lam M) -
        (M : ℝ) ^ 2 * WallInverse.bias hl M (WallInverse.defect hl f)) atTop _).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    have hpb := WallInverse.price_balance hl hM (lifted hl hf4) ((lift_reg hl hf4).of_le (by norm_num))
    rw [WallInverse.zero_base hl bey (lifted hl hf4) (lift_reg hl hf4)] at hpb
    have hbb := WallInverse.bias_balance hl hf4 hM
    rw [← hfP, show WallInverse.bias hl M f = WallInverse.error hl M (WallInverse.lift lam f) - WallInverse.bias hl M (WallInverse.defect hl f) by linarith]; ring
  have hmean_eq : ∀ M : ℕ, 2 ≤ M →
      (∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M)) =
        (M : ℝ) * (WallInverse.bias hl M f + ∫ t, f t ∂(qLaw hl : Measure ℝ)) := fun M hM => by
    haveI := probability hl hM; have hMR : (0 : ℝ) < M := by positivity
    unfold realLinearStat
    rw [nativeWallLaw_integral_eq_ordered hl (Nat.lt_of_lt_of_le (by decide : 0 < 2) hM)
      (F := fun x : Fin M → ℝ => ∑ i : Fin M, f (x i))
      (continuous_finset_sum Finset.univ fun i _ => hf4.continuous.comp (continuous_apply i))
      (fun σ x => Fintype.sum_equiv σ (fun i => f (x (σ i))) (fun i => f (x i)) (fun _ => rfl))]
    have hi_s : Integrable (fun X : Fin M → ℝ => (M : ℝ)⁻¹ * ∑ i : Fin M, f (X i)) (WallInverse.law lam M) :=
      wall_int hl hM (continuous_const.mul (continuous_finset_sum Finset.univ fun i _ => hf4.continuous.comp (continuous_apply i)))
    unfold WallInverse.bias delta sample
    rw [integral_sub hi_s (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    field_simp [hMR.ne']; ring
  have hm0 : rh.meanCoeff 0 f = 0 := (rh_mean_coeffs_eq_bg_on_weightedPoly bg rh p).2.1
  have hasymp := rh.hMean_asymp p
  have hinv : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hm_neg1 : rh.meanCoeff (-1) f = ∫ t, f t ∂(qLaw hl : Measure ℝ) := by
    have h1 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M)) atTop (𝓝 (rh.meanCoeff (-1) f)) := by
      have hrem : Tendsto (fun M : ℕ => ((M : ℝ) ^ (3 : ℕ))⁻¹ * (((M : ℝ) ^ (2 : ℕ)) *
          |(∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
            ((M : ℝ) * rh.meanCoeff (-1) f + rh.meanCoeff 0 f + (M : ℝ)⁻¹ * rh.meanCoeff 1 f + ((M : ℝ) ^ (2 : ℕ))⁻¹ * rh.meanCoeff 2 f)|))
          atTop (𝓝 0) := by simpa [inv_pow, mul_zero] using (hinv.pow 3).mul hasymp
      have hdiff0 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M) -
          (rh.meanCoeff (-1) f + (M : ℝ)⁻¹ ^ 2 * rh.meanCoeff 1 f + (M : ℝ)⁻¹ ^ 3 * rh.meanCoeff 2 f)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (hrem.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun M hM => ?_))
        have hMp : (0 : ℝ) < M := by positivity
        dsimp only; rw [hm0, add_zero, Real.norm_eq_abs, ← mul_assoc,
          ← abs_of_pos (show 0 < ((M : ℝ) ^ 3)⁻¹ * (M : ℝ) ^ 2 by positivity), ← abs_mul]
        congr 1; field_simp [hMp.ne']
      have htail : Tendsto (fun M : ℕ => rh.meanCoeff (-1) f + (M : ℝ)⁻¹ ^ 2 * rh.meanCoeff 1 f + (M : ℝ)⁻¹ ^ 3 * rh.meanCoeff 2 f)
          atTop (𝓝 (rh.meanCoeff (-1) f)) := by
        simpa [zero_pow, zero_mul, add_zero] using (tendsto_const_nhds.add ((hinv.pow 2).mul_const _)).add ((hinv.pow 3).mul_const _)
      simpa [_root_.zero_add] using (hdiff0.add htail).congr fun M => by ring
    have h2 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M)) atTop (𝓝 (∫ t, f t ∂(qLaw hl : Measure ℝ))) := by
      have hbias0 : Tendsto (fun M : ℕ => WallInverse.bias hl M f) atTop (𝓝 0) := by
        simpa [mul_zero] using (hinv.mul (WallInverse.raw_smooth hl bey hf4)).congr'
          ((eventually_ge_atTop (1 : ℕ)).mono fun M hM => by
            have hMp : (0 : ℝ) < M := by positivity
            rw [← mul_assoc, inv_mul_cancel₀ hMp.ne', one_mul])
      simpa [_root_.zero_add] using (hbias0.add tendsto_const_nhds).congr' ((eventually_ge_atTop (2 : ℕ)).mono fun M hM => by
        have hMp : (0 : ℝ) < M := by positivity
        rw [hmean_eq M hM, ← mul_assoc, inv_mul_cancel₀ hMp.ne', one_mul])
    exact tendsto_nhds_unique h1 h2
  have hrh : Tendsto (fun M : ℕ => (M : ℝ) ^ 2 * WallInverse.bias hl M f) atTop (𝓝 (rh.meanCoeff 1 f)) := by
    have hrem : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * (((M : ℝ) ^ (2 : ℕ)) *
        |(∫ x, realLinearStat f x ∂(nativeWallLaw (canonicalHeatQ lam) M)) -
          ((M : ℝ) * rh.meanCoeff (-1) f + rh.meanCoeff 0 f + (M : ℝ)⁻¹ * rh.meanCoeff 1 f + ((M : ℝ) ^ (2 : ℕ))⁻¹ * rh.meanCoeff 2 f)|))
        atTop (𝓝 0) := by simpa [mul_zero] using hinv.mul hasymp
    have hdiff0 : Tendsto (fun M : ℕ => (M : ℝ) ^ 2 * WallInverse.bias hl M f - (rh.meanCoeff 1 f + (M : ℝ)⁻¹ * rh.meanCoeff 2 f)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (hrem.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun M hM => ?_))
      have hMp : (0 : ℝ) < M := by positivity
      dsimp only; rw [hmean_eq M hM, hm0, hm_neg1, add_zero, Real.norm_eq_abs, ← mul_assoc,
        ← abs_of_pos (show 0 < (M : ℝ)⁻¹ * (M : ℝ) ^ 2 by positivity), ← abs_mul]
      congr 1; field_simp [hMp.ne']; ring
    have htail : Tendsto (fun M : ℕ => rh.meanCoeff 1 f + (M : ℝ)⁻¹ * rh.meanCoeff 2 f) atTop (𝓝 (rh.meanCoeff 1 f)) := by
      simpa [zero_mul, add_zero] using tendsto_const_nhds.add (hinv.mul_const _)
    simpa [_root_.zero_add] using (hdiff0.add htail).congr fun M => by ring
  exact tendsto_nhds_unique hrh hward

end FixedEllHandleIdentity

end SixBirdsBH.Replica.Gravitational.PacketWard
