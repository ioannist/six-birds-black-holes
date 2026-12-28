import SixBirdsBH.Replica.Gravitational.PacketPhysicalHandle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Weighted Fixed-`ℓ` Covariance Extension, Physical Annulus Limit, and Paired Return

Completes the annulus branch and paired physical return:
1. Establishes two-step integration-by-parts decay `|chebFourierCoeff a f k| ≤ C ‖f‖_{C^2} / k^2`
   for `ContDiff ℝ 2 f`, absolute summability of `fixedEllAnnulusCov a f g = ∑' k, k f̂_k ĝ_k`,
   and transfers `rh.covCoeff 0` from weighted polynomials (`rh_covCoeff_zero_eq_annulusCovPoly`)
   to all weighted `C^{24}` tests and all compactly supported `C^{24}` tests inside `(-a, a)`.
2. Proves the exact angular scaling `chebFourierCoeff a (w ∘ physicalEnergy q) k = lam * physicalTrumpetEll lam w (k * lam)`,
   uniform compact `s`-support, uniform two-IBP decay `C / (1 + b^2)`, uniform convergence on
   compact intervals, and `C b^{-3}` tail control, yielding
   `rh_lam.covCoeff 0 (w₁ ∘ physicalEnergy q) (w₂ ∘ physicalEnergy q) → ∫_{b > 0} b T₁(b) T₂(b) db`.
3. Exports the paired handle-and-annulus physical return for arbitrary parameterized compact
   `C^{24}` test families on `(0, ∞)` (keeping the canonical `1/(2N)` family and any separate
   operational `1/(4N)` family completely distinct) and instantiates it on the canonical `N`-packet
   squared-amplitude family.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketWard

open MeasureTheory MeasureTheory.Measure Set Filter Real Polynomial
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
open SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open scoped ENNReal Topology BigOperators Interval

set_option maxHeartbeats 1500000

/-! ### Section 1: Two-IBP Decay and Weighted `C^{24}` Covariance Extension -/

section WeightedCovExtension

/-- Fixed-`ℓ` annulus covariance bilinear form `∑_{k ≥ 1} k f̂_k ĝ_k` (the `k = 0` term vanishes). -/
def fixedEllAnnulusCov (a : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * chebFourierCoeff a f k * chebFourierCoeff a g k

/-- Shared two-step integration by parts for cosine integrals on `[0, L]` when the boundary terms
`g(L) sin(b L)`, `g'(0)`, and `g'(L)` vanish. -/
private theorem cos_integral_ibp2 {L b : ℝ} (hb : b ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hgL : g L * Real.sin (b * L) = 0) (hg'0 : deriv g 0 = 0) (hg'L : deriv g L = 0) :
    ∫ t in (0 : ℝ)..L, g t * Real.cos (b * t) =
      -(1 / b ^ 2) * ∫ t in (0 : ℝ)..L, deriv (deriv g) t * Real.cos (b * t) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hv1 : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt (fun s => Real.sin (b * s) / b) (Real.cos (b * t)) t :=
    fun t _ => by
      have h1 := (Real.hasDerivAt_sin (b * t)).comp t ((hasDerivAt_id t).const_mul b)
      convert h1.div_const b using 1; field_simp [hb]
  have hv2 : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt (fun s => -(Real.cos (b * s) / b)) (Real.sin (b * t)) t :=
    fun t _ => by
      have h1 := (Real.hasDerivAt_cos (b * t)).comp t ((hasDerivAt_id t).const_mul b)
      convert (h1.div_const b).neg using 1; field_simp [hb]
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g) (v := fun s => Real.sin (b * s) / b)
    (u' := deriv g) (v' := fun s => Real.cos (b * s))
    (fun t _ => (hg1.differentiable one_ne_zero t).hasDerivAt) hv1
    ((hg1.continuous_deriv le_rfl).intervalIntegrable 0 L)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L)
  have hbdy1 : g L * (Real.sin (b * L) / b) - g 0 * (Real.sin (b * 0) / b) = 0 := by
    rw [mul_zero, Real.sin_zero, zero_div, mul_zero, sub_zero, ← mul_div_assoc, hgL, zero_div]
  rw [hbdy1, _root_.zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := deriv g) (v := fun s => -(Real.cos (b * s) / b))
    (u' := deriv (deriv g)) (v' := fun s => Real.sin (b * s))
    (fun t _ => (hdg.differentiable one_ne_zero t).hasDerivAt) hv2
    ((hdg.continuous_deriv le_rfl).intervalIntegrable 0 L)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L)
  have hbdy2 : deriv g L * -(Real.cos (b * L) / b) - deriv g 0 * -(Real.cos (b * 0) / b) = 0 := by
    rw [hg'L, hg'0]; ring
  rw [hbdy2, _root_.zero_sub] at hibp2
  have h1 : (∫ t in (0 : ℝ)..L, deriv g t * (Real.sin (b * t) / b)) =
      (1 / b) * ∫ t in (0 : ℝ)..L, deriv g t * Real.sin (b * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have h2 : (∫ t in (0 : ℝ)..L, deriv (deriv g) t * -(Real.cos (b * t) / b)) =
      -(1 / b) * ∫ t in (0 : ℝ)..L, deriv (deriv g) t * Real.cos (b * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hibp1, h1, hibp2, h2]; ring

/-- Explicit `O(k^{-2})` bound on `chebFourierCoeff a f k` (`k ≥ 1`) for `ContDiff ℝ 2 f`. -/
theorem chebFourierCoeff_abs_le {a M₁ M₂ : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hM₁ : ∀ x ∈ Icc (-a) a, |deriv f x| ≤ M₁)
    (hM₂ : ∀ x ∈ Icc (-a) a, |deriv (deriv f) x| ≤ M₂)
    {k : ℕ} (hk : 1 ≤ k) :
    |chebFourierCoeff a f k| ≤ (a ^ 2 * M₂ + a * M₁) / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  let g : ℝ → ℝ := fun θ => f (a * Real.cos θ)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.mul Real.contDiff_cos)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hdg_eq : ∀ θ, HasDerivAt g (-(a * Real.sin θ) * deriv f (a * Real.cos θ)) θ := fun θ => by
    have h1 := ((hf1.differentiable one_ne_zero (a * Real.cos θ)).hasDerivAt).comp θ
      ((Real.hasDerivAt_cos θ).const_mul a)
    convert h1 using 1; ring
  have hdg_fun : deriv g = fun θ => -(a * Real.sin θ) * deriv f (a * Real.cos θ) :=
    funext fun θ => (hdg_eq θ).deriv
  have hddg_eq : ∀ θ, HasDerivAt (deriv g)
      (a ^ 2 * Real.sin θ ^ 2 * deriv (deriv f) (a * Real.cos θ) -
        a * Real.cos θ * deriv f (a * Real.cos θ)) θ := fun θ => by
    rw [hdg_fun]
    have h1 : HasDerivAt (fun s => -(a * Real.sin s)) (-(a * Real.cos θ)) θ :=
      ((Real.hasDerivAt_sin θ).const_mul a).neg
    have h2 : HasDerivAt (fun s => deriv f (a * Real.cos s))
        (deriv (deriv f) (a * Real.cos θ) * (a * -Real.sin θ)) θ := by
      simpa only [Function.comp_def] using
        ((hdf.differentiable one_ne_zero (a * Real.cos θ)).hasDerivAt).comp θ
          ((Real.hasDerivAt_cos θ).const_mul a)
    convert h1.mul h2 using 1; ring
  have hsin_kπ : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
  have hibp := cos_integral_ibp2 (L := Real.pi) (b := (k : ℝ)) hk_pos.ne' hg
    (by rw [hsin_kπ, mul_zero])
    (by rw [hdg_fun]; simp)
    (by rw [hdg_fun]; simp)
  have hbound : ∀ θ ∈ uIoc (0 : ℝ) Real.pi,
      ‖deriv (deriv g) θ * Real.cos ((k : ℝ) * θ)‖ ≤ a ^ 2 * M₂ + a * M₁ := fun θ _ => by
    have hmem : a * Real.cos θ ∈ Icc (-a) a := by
      have hc := abs_cos_le_one θ
      rw [abs_le] at hc
      exact ⟨by nlinarith, by nlinarith⟩
    rw [(hddg_eq θ).deriv, Real.norm_eq_abs, abs_mul]
    have hcos_le : |Real.cos ((k : ℝ) * θ)| ≤ 1 := abs_cos_le_one _
    have h1 : |a ^ 2 * Real.sin θ ^ 2 * deriv (deriv f) (a * Real.cos θ)| ≤ a ^ 2 * M₂ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg (Real.sin θ))]
      have hsin2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
      have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ _ hmem)
      calc a ^ 2 * Real.sin θ ^ 2 * |deriv (deriv f) (a * Real.cos θ)|
          ≤ a ^ 2 * 1 * M₂ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsin2 (sq_nonneg a)) (hM₂ _ hmem) (abs_nonneg _) (by positivity)
        _ = a ^ 2 * M₂ := by ring
    have h2 : |a * Real.cos θ * deriv f (a * Real.cos θ)| ≤ a * M₁ := by
      rw [abs_mul, abs_mul, abs_of_pos ha]
      have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ _ hmem)
      calc a * |Real.cos θ| * |deriv f (a * Real.cos θ)|
          ≤ a * 1 * M₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_cos_le_one θ) ha.le) (hM₁ _ hmem) (abs_nonneg _) (by positivity)
        _ = a * M₁ := by ring
    have h3 : |a ^ 2 * Real.sin θ ^ 2 * deriv (deriv f) (a * Real.cos θ) -
        a * Real.cos θ * deriv f (a * Real.cos θ)| ≤ a ^ 2 * M₂ + a * M₁ :=
      (abs_sub _ _).trans (add_le_add h1 h2)
    exact (mul_le_of_le_one_right (abs_nonneg _) hcos_le).trans h3
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hint_le
  unfold chebFourierCoeff
  rw [one_div]
  change |Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g θ * Real.cos ((k : ℝ) * θ)| ≤ _
  rw [hibp, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_mul, abs_neg,
    abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hk_pos))]
  calc Real.pi⁻¹ * (1 / (k : ℝ) ^ 2 * |∫ t in (0 : ℝ)..Real.pi, deriv (deriv g) t * Real.cos ((k : ℝ) * t)|)
      ≤ Real.pi⁻¹ * (1 / (k : ℝ) ^ 2 * ((a ^ 2 * M₂ + a * M₁) * Real.pi)) := by
        gcongr
    _ = (a ^ 2 * M₂ + a * M₁) / (k : ℝ) ^ 2 := by field_simp [Real.pi_ne_zero, hk_pos.ne']

/-- Uniform `C^2` bound `|chebFourierCoeff a f k| ≤ C / k^2` for any `ContDiff ℝ 2 f`. -/
private theorem exists_chebFourierCoeff_bound {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → |chebFourierCoeff a f k| ≤ C / (k : ℝ) ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    (hf1.continuous_deriv le_rfl).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    (hdf.continuous_deriv le_rfl).continuousOn
  refine ⟨a ^ 2 * max B₂ 0 + a * max B₁ 0, by positivity, fun k hk =>
    chebFourierCoeff_abs_le ha hf (fun x hx => (hB₁ x hx).trans (le_max_left _ _))
      (fun x hx => (hB₂ x hx).trans (le_max_left _ _)) hk⟩

/-- Absolute summability of `fixedEllAnnulusCov a f g` for all `ContDiff ℝ 2` functions. -/
theorem fixedEllAnnulusCov_summable {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Summable (fun k : ℕ => (k : ℝ) * chebFourierCoeff a f k * chebFourierCoeff a g k) := by
  obtain ⟨Cf, hCf, hbf⟩ := exists_chebFourierCoeff_bound ha hf
  obtain ⟨Cg, hCg, hbg⟩ := exists_chebFourierCoeff_bound ha hg
  refine Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left (Cf * Cg)) fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hk_pos]
    calc (k : ℝ) * |chebFourierCoeff a f k| * |chebFourierCoeff a g k|
        ≤ (k : ℝ) * (Cf / (k : ℝ) ^ 2) * (Cg / (k : ℝ) ^ 2) := by
          gcongr; exact hbf k hk; exact hbg k hk
      _ = Cf * Cg * (1 / (k : ℝ) ^ 3) := by field_simp [hk_pos.ne']
      _ ≤ Cf * Cg * (1 / (k : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCf hCg)
          exact one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (by nlinarith)

theorem annulusCovPoly_eq_fixedEllAnnulusCov {a : ℝ} (ha : a ≠ 0) (p r : Polynomial ℝ) :
    annulusCovPoly a p r = fixedEllAnnulusCov a (fun t => p.eval t) (fun t => r.eval t) := by
  unfold annulusCovPoly fixedEllAnnulusCov
  rw [tsum_eq_sum (s := Finset.Icc 1 (max p.natDegree r.natDegree))]
  intro k hk
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with h0 | hgt
  · have hk0 : k = 0 := by omega
    subst hk0; simp
  · have hp : p.natDegree < k := lt_of_le_of_lt (le_max_left _ _) hgt
    rw [chebFourierCoeff_poly_eq_zero_of_gt ha p hp]; ring

private theorem deriv_le_c24Norm {b : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 24 h)
    {k : ℕ} (hk : k < 25) {x : ℝ} (hx : x ∈ Icc (-b) b) :
    |iteratedDeriv k h x| ≤ c24Norm b h := by
  have hc : Continuous (fun t => |iteratedDeriv k h t|) :=
    ((hh.continuous_iteratedDeriv k (by exact_mod_cast Nat.le_of_lt_succ hk)).abs)
  have hbdd : BddAbove ((fun t => |iteratedDeriv k h t|) '' Icc (-b) b) :=
    (isCompact_Icc.image hc).bddAbove
  calc |iteratedDeriv k h x|
      ≤ sSup ((fun t => |iteratedDeriv k h t|) '' Icc (-b) b) := le_csSup hbdd ⟨x, hx, rfl⟩
    _ ≤ c24Norm b h := by
        unfold c24Norm
        refine Finset.single_le_sum (f := fun j => sSup ((fun t => |iteratedDeriv j h t|) '' Icc (-b) b))
          (fun j _ => Real.sSup_nonneg ?_) (Finset.mem_range.mpr hk)
        rintro z ⟨t, _, rfl⟩; exact abs_nonneg _

private theorem weightedEdge_c2_le_c24Norm {lam : ℝ} (hl : 0 < lam) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : ℝ → ℝ), ContDiff ℝ 24 h →
      ∀ k : ℕ, 1 ≤ k →
        |chebFourierCoeff (bohrRawRadius lam) (weightedEdge (bohrRawRadius lam) h) k| ≤
          K * c24Norm (WallInverse.wall lam) h / (k : ℝ) ^ 2 := by
  let a := bohrRawRadius lam
  let b := WallInverse.wall lam
  have ha : 0 < a := div_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))))
  have hab : a < b := WallInverse.band_inside hl
  let W : ℝ → ℝ := fun x => (a ^ 2 - x ^ 2) ^ edgeWeightExponent
  have hW : ContDiff ℝ 2 W := ((contDiff_const.sub (contDiff_id.pow 2)).pow edgeWeightExponent)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hdW : ContDiff ℝ 1 (deriv W) := (contDiff_succ_iff_deriv.mp hW).2.2
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hW.continuous.continuousOn
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn (hW1.continuous_deriv le_rfl).continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn (hdW.continuous_deriv le_rfl).continuousOn
  let B : ℝ := max (max B0 B1) (max B2 0) + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  refine ⟨(a ^ 2 * (4 * B) + a * (2 * B)), by positivity, fun h hh k hk => ?_⟩
  let N := c24Norm b h
  have hN_nn : 0 ≤ N := c24Norm_nonneg b h
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hdh : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh2).2.2
  have hwf : ContDiff ℝ 2 (weightedEdge a h) := hW.mul hh2
  have hderiv1 : ∀ x, deriv (weightedEdge a h) x = deriv W x * h x + W x * deriv h x := fun x =>
    ((hW1.differentiable one_ne_zero x).hasDerivAt.mul (hh1.differentiable one_ne_zero x).hasDerivAt).deriv
  have hderiv2 : ∀ x, deriv (deriv (weightedEdge a h)) x =
      deriv (deriv W) x * h x + 2 * deriv W x * deriv h x + W x * deriv (deriv h) x := fun x => by
    rw [show deriv (weightedEdge a h) = deriv W * h + W * deriv h from funext hderiv1]
    have hd1 := (hdW.differentiable one_ne_zero x).hasDerivAt.mul (hh1.differentiable one_ne_zero x).hasDerivAt
    have hd2 := (hW1.differentiable one_ne_zero x).hasDerivAt.mul (hdh.differentiable one_ne_zero x).hasDerivAt
    rw [(hd1.add hd2).deriv]; ring
  have hM1 : ∀ x ∈ Icc (-a) a, |deriv (weightedEdge a h) x| ≤ 2 * B * N := fun x hx => by
    have hxb : x ∈ Icc (-b) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h0 : |h x| ≤ N := by simpa [iteratedDeriv_zero] using deriv_le_c24Norm hh (k := 0) (by norm_num) hxb
    have h1 : |deriv h x| ≤ N := by simpa [iteratedDeriv_one] using deriv_le_c24Norm hh (k := 1) (by norm_num) hxb
    have hw0 : |W x| ≤ B := (hB0 x hx).trans (by dsimp only [B]; linarith [le_max_left B0 B1, le_max_left (max B0 B1) (max B2 0)])
    have hw1 : |deriv W x| ≤ B := (hB1 x hx).trans (by dsimp only [B]; linarith [le_max_right B0 B1, le_max_left (max B0 B1) (max B2 0)])
    rw [hderiv1 x]
    calc |deriv W x * h x + W x * deriv h x|
        ≤ |deriv W x| * |h x| + |W x| * |deriv h x| := by
          simpa only [abs_mul] using abs_add_le (deriv W x * h x) (W x * deriv h x)
      _ ≤ B * N + B * N := add_le_add (mul_le_mul hw1 h0 (abs_nonneg _) hB_pos.le)
            (mul_le_mul hw0 h1 (abs_nonneg _) hB_pos.le)
      _ = 2 * B * N := by ring
  have hM2 : ∀ x ∈ Icc (-a) a, |deriv (deriv (weightedEdge a h)) x| ≤ 4 * B * N := fun x hx => by
    have hxb : x ∈ Icc (-b) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h0 : |h x| ≤ N := by simpa [iteratedDeriv_zero] using deriv_le_c24Norm hh (k := 0) (by norm_num) hxb
    have h1 : |deriv h x| ≤ N := by simpa [iteratedDeriv_one] using deriv_le_c24Norm hh (k := 1) (by norm_num) hxb
    have h2 : |deriv (deriv h) x| ≤ N := by
      have := deriv_le_c24Norm hh (k := 2) (by norm_num) hxb
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using this
    have hw0 : |W x| ≤ B := (hB0 x hx).trans (by dsimp only [B]; linarith [le_max_left B0 B1, le_max_left (max B0 B1) (max B2 0)])
    have hw1 : |deriv W x| ≤ B := (hB1 x hx).trans (by dsimp only [B]; linarith [le_max_right B0 B1, le_max_left (max B0 B1) (max B2 0)])
    have hw2 : |deriv (deriv W) x| ≤ B := (hB2 x hx).trans (by dsimp only [B]; linarith [le_max_left B2 0, le_max_right (max B0 B1) (max B2 0)])
    rw [hderiv2 x]
    have ht1 := abs_add_le (deriv (deriv W) x * h x + 2 * deriv W x * deriv h x) (W x * deriv (deriv h) x)
    have ht2 := abs_add_le (deriv (deriv W) x * h x) (2 * deriv W x * deriv h x)
    have ha1 : |deriv (deriv W) x * h x| ≤ B * N := by
      rw [abs_mul]; exact mul_le_mul hw2 h0 (abs_nonneg _) hB_pos.le
    have ha2 : |2 * deriv W x * deriv h x| ≤ 2 * B * N := by
      rw [abs_mul, abs_mul, abs_of_pos (two_pos (α := ℝ))]
      have := mul_le_mul hw1 h1 (abs_nonneg _) hB_pos.le; linarith
    have ha3 : |W x * deriv (deriv h) x| ≤ B * N := by
      rw [abs_mul]; exact mul_le_mul hw0 h2 (abs_nonneg _) hB_pos.le
    linarith
  have hres := chebFourierCoeff_abs_le ha hwf hM1 hM2 hk
  calc |chebFourierCoeff a (weightedEdge a h) k|
      ≤ (a ^ 2 * (4 * B * N) + a * (2 * B * N)) / (k : ℝ) ^ 2 := hres
    _ = (a ^ 2 * (4 * B) + a * (2 * B)) * N / (k : ℝ) ^ 2 := by ring

private theorem chebFourierCoeff_sub {a : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    chebFourierCoeff a (fun x => f x - g x) k = chebFourierCoeff a f k - chebFourierCoeff a g k := by
  unfold chebFourierCoeff
  have hi1 : IntervalIntegrable (fun θ => f (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
    ((hf.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hi2 : IntervalIntegrable (fun θ => g (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
    ((hg.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi, (f (a * Real.cos θ) - g (a * Real.cos θ)) * Real.cos ((k : ℝ) * θ)) =
      (∫ θ in (0 : ℝ)..Real.pi, f (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)) -
      (∫ θ in (0 : ℝ)..Real.pi, g (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [hcongr, mul_sub]

private theorem poly_contDiff24_annulus (p : Polynomial ℝ) : ContDiff ℝ 24 (fun t => p.eval t) := by
  have heq : (fun t => p.eval t) = fun t => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k :=
    funext fun t => p.eval_eq_sum_range t
  rw [heq]; exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)

/-- **Fixed-`ℓ` Annulus Covariance Identity on All Weighted `C^{24}` Tests.** -/
theorem rh_covCoeff_zero_eq_fixedEllAnnulusCov_weighted_c24 (bey : BeyTheorem24) {lam : ℝ} {hl : 0 < lam}
    (rh : WeightedRHFixedEllExpansion lam hl) {h₁ h₂ : ℝ → ℝ} (hh₁ : ContDiff ℝ 24 h₁) (hh₂ : ContDiff ℝ 24 h₂) :
    let a := bohrRawRadius lam
    rh.covCoeff 0 (weightedEdge a h₁) (weightedEdge a h₂) =
      fixedEllAnnulusCov a (weightedEdge a h₁) (weightedEdge a h₂) := by
  intro a
  have ha : 0 < a := div_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))))
  have hb : 0 < WallInverse.wall lam := WallInverse.wall_pos hl
  obtain ⟨K, hK_pos, hK⟩ := weightedEdge_c2_le_c24Norm hl
  let b := WallInverse.wall lam
  have hzeta : (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2) = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hlip : ∀ (p₁ p₂ : Polynomial ℝ),
      |fixedEllAnnulusCov a (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) -
        fixedEllAnnulusCov a (weightedEdge a h₁) (weightedEdge a h₂)| ≤
        (K ^ 2 * (Real.pi ^ 2 / 6)) *
          (c24Norm b (fun t => p₁.eval t - h₁ t) * (c24Norm b h₂ + c24Norm b (fun t => p₂.eval t - h₂ t)) +
            c24Norm b h₁ * c24Norm b (fun t => p₂.eval t - h₂ t)) := fun p₁ p₂ => by
    have hp₁ := poly_contDiff24_annulus p₁
    have hp₂ := poly_contDiff24_annulus p₂
    have hW : ContDiff ℝ 2 (fun x : ℝ => (a ^ 2 - x ^ 2) ^ edgeWeightExponent) :=
      (contDiff_const.sub (contDiff_id.pow 2)).pow edgeWeightExponent
    have hs1 := fixedEllAnnulusCov_summable ha
      (show ContDiff ℝ 2 (weightedEdge a fun t => p₁.eval t) from hW.mul (hp₁.of_le (by norm_num)))
      (show ContDiff ℝ 2 (weightedEdge a fun t => p₂.eval t) from hW.mul (hp₂.of_le (by norm_num)))
    have hs2 := fixedEllAnnulusCov_summable ha
      (show ContDiff ℝ 2 (weightedEdge a h₁) from hW.mul (hh₁.of_le (by norm_num)))
      (show ContDiff ℝ 2 (weightedEdge a h₂) from hW.mul (hh₂.of_le (by norm_num)))
    unfold fixedEllAnnulusCov
    rw [← hs1.tsum_sub hs2]
    let C : ℝ := K ^ 2 * (c24Norm b (fun t => p₁.eval t - h₁ t) *
        (c24Norm b h₂ + c24Norm b (fun t => p₂.eval t - h₂ t)) +
      c24Norm b h₁ * c24Norm b (fun t => p₂.eval t - h₂ t))
    have hC_nn : 0 ≤ C := by
      have := c24Norm_nonneg b h₁; have := c24Norm_nonneg b h₂
      have := c24Norm_nonneg b (fun t => p₁.eval t - h₁ t)
      have := c24Norm_nonneg b (fun t => p₂.eval t - h₂ t)
      positivity
    have hterm_le : ∀ k : ℕ,
        ‖(k : ℝ) * chebFourierCoeff a (weightedEdge a (fun t => p₁.eval t)) k *
            chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k -
          (k : ℝ) * chebFourierCoeff a (weightedEdge a h₁) k *
            chebFourierCoeff a (weightedEdge a h₂) k‖ ≤ C * (1 / (k : ℝ) ^ 2) := fun k => by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk_pos : (0 : ℝ) < k := by positivity
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hd1 : chebFourierCoeff a (weightedEdge a (fun t => p₁.eval t)) k -
            chebFourierCoeff a (weightedEdge a h₁) k =
            chebFourierCoeff a (weightedEdge a (fun t => p₁.eval t - h₁ t)) k := by
          rw [show weightedEdge a (fun t => p₁.eval t - h₁ t) =
              fun t => weightedEdge a (fun u => p₁.eval u) t - weightedEdge a h₁ t from
              funext fun t => by unfold weightedEdge; ring]
          exact (chebFourierCoeff_sub (hW.continuous.mul p₁.continuous) (hW.continuous.mul hh₁.continuous) k).symm
        have hd2 : chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k -
            chebFourierCoeff a (weightedEdge a h₂) k =
            chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t - h₂ t)) k := by
          rw [show weightedEdge a (fun t => p₂.eval t - h₂ t) =
              fun t => weightedEdge a (fun u => p₂.eval u) t - weightedEdge a h₂ t from
              funext fun t => by unfold weightedEdge; ring]
          exact (chebFourierCoeff_sub (hW.continuous.mul p₂.continuous) (hW.continuous.mul hh₂.continuous) k).symm
        have hsplit : (k : ℝ) * chebFourierCoeff a (weightedEdge a (fun t => p₁.eval t)) k *
              chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k -
            (k : ℝ) * chebFourierCoeff a (weightedEdge a h₁) k *
              chebFourierCoeff a (weightedEdge a h₂) k =
            (k : ℝ) * (chebFourierCoeff a (weightedEdge a (fun t => p₁.eval t - h₁ t)) k *
              chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k +
            chebFourierCoeff a (weightedEdge a h₁) k *
              chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t - h₂ t)) k) := by
          rw [← hd1, ← hd2]; ring
        have hfp2_le : |chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k| ≤
            K * (c24Norm b h₂ + c24Norm b (fun t => p₂.eval t - h₂ t)) / (k : ℝ) ^ 2 := by
          have hadd : chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k =
              chebFourierCoeff a (weightedEdge a h₂) k +
                chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t - h₂ t)) k := by linarith [hd2]
          rw [hadd]
          calc |chebFourierCoeff a (weightedEdge a h₂) k +
                chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t - h₂ t)) k|
              ≤ |chebFourierCoeff a (weightedEdge a h₂) k| +
                |chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t - h₂ t)) k| := abs_add_le _ _
            _ ≤ K * c24Norm b h₂ / (k : ℝ) ^ 2 +
                K * c24Norm b (fun t => p₂.eval t - h₂ t) / (k : ℝ) ^ 2 :=
                add_le_add (hK h₂ hh₂ k hk) (hK _ (hp₂.sub hh₂) k hk)
            _ = _ := by ring
        rw [hsplit, Real.norm_eq_abs, abs_mul, abs_of_pos hk_pos]
        have hb1 := hK _ (hp₁.sub hh₁) k hk
        have hb2 := hK h₁ hh₁ k hk
        have hb3 := hK _ (hp₂.sub hh₂) k hk
        have hsum_le : |chebFourierCoeff a (weightedEdge a (fun t => p₁.eval t - h₁ t)) k *
              chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k +
            chebFourierCoeff a (weightedEdge a h₁) k *
              chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t - h₂ t)) k| ≤
            C / (k : ℝ) ^ 4 := by
          calc _ ≤ |chebFourierCoeff a (weightedEdge a (fun t => p₁.eval t - h₁ t)) k| *
                |chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k| +
              |chebFourierCoeff a (weightedEdge a h₁) k| *
                |chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t - h₂ t)) k| := by
                exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
            _ ≤ (K * c24Norm b (fun t => p₁.eval t - h₁ t) / (k : ℝ) ^ 2) *
                (K * (c24Norm b h₂ + c24Norm b (fun t => p₂.eval t - h₂ t)) / (k : ℝ) ^ 2) +
              (K * c24Norm b h₁ / (k : ℝ) ^ 2) *
                (K * c24Norm b (fun t => p₂.eval t - h₂ t) / (k : ℝ) ^ 2) :=
                add_le_add
                  (mul_le_mul hb1 hfp2_le (abs_nonneg _) (by have := c24Norm_nonneg b (fun t => p₁.eval t - h₁ t); positivity))
                  (mul_le_mul hb2 hb3 (abs_nonneg _) (by have := c24Norm_nonneg b h₁; positivity))
            _ = C / (k : ℝ) ^ 4 := by dsimp only [C]; ring
        calc (k : ℝ) * |chebFourierCoeff a (weightedEdge a (fun t => p₁.eval t - h₁ t)) k *
                chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t)) k +
              chebFourierCoeff a (weightedEdge a h₁) k *
                chebFourierCoeff a (weightedEdge a (fun t => p₂.eval t - h₂ t)) k|
            ≤ (k : ℝ) * (C / (k : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hsum_le hk_pos.le
          _ = C * (1 / (k : ℝ) ^ 3) := by field_simp [hk_pos.ne']
          _ ≤ C * (1 / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (by nlinarith)) hC_nn
    have hnorm := norm_tsum_le_tsum_norm (hs1.sub hs2).norm
    have hle := Summable.tsum_le_tsum hterm_le (hs1.sub hs2).norm (hasSum_zeta_two.summable.mul_left C)
    rw [Real.norm_eq_abs] at hnorm
    rw [tsum_mul_left, hzeta] at hle
    exact (hnorm.trans hle).trans_eq (by dsimp only [C]; ring)
  by_contra hne
  let ε : ℝ := |rh.covCoeff 0 (weightedEdge a h₁) (weightedEdge a h₂) -
      fixedEllAnnulusCov a (weightedEdge a h₁) (weightedEdge a h₂)|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ₁, hδ₁, hcont⟩ := rh.hCov_cont 0 h₁ h₂ hh₁ hh₂ (ε / 2) (half_pos hε)
  let M_norm : ℝ := K ^ 2 * (Real.pi ^ 2 / 6) * (c24Norm b h₁ + c24Norm b h₂ + 1) + 1
  have hM_pos : 0 < M_norm := by
    have := c24Norm_nonneg b h₁; have := c24Norm_nonneg b h₂; dsimp only [M_norm]; positivity
  let δ : ℝ := min (min δ₁ 1) (ε / (2 * M_norm))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (div_pos hε (by positivity))
  obtain ⟨p₁, hp₁⟩ := exists_poly_c24_near hb hh₁ hδ_pos
  obtain ⟨p₂, hp₂⟩ := exists_poly_c24_near hb hh₂ hδ_pos
  have h1 := hcont (fun t => p₁.eval t) (fun t => p₂.eval t)
    (poly_contDiff24_annulus p₁) (poly_contDiff24_annulus p₂)
    (hp₁.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hp₂.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 : |fixedEllAnnulusCov a (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) -
      fixedEllAnnulusCov a (weightedEdge a h₁) (weightedEdge a h₂)| < ε / 2 := by
    have hd1_le : c24Norm b (fun t => p₁.eval t - h₁ t) < δ := hp₁
    have hd2_le : c24Norm b (fun t => p₂.eval t - h₂ t) < δ := hp₂
    have hd2_1 : c24Norm b (fun t => p₂.eval t - h₂ t) ≤ 1 :=
      (hd2_le.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hnn1 : 0 ≤ c24Norm b (fun t => p₁.eval t - h₁ t) := c24Norm_nonneg b _
    have hnn2 : 0 ≤ c24Norm b (fun t => p₂.eval t - h₂ t) := c24Norm_nonneg b _
    have hnh1 : 0 ≤ c24Norm b h₁ := c24Norm_nonneg b _
    have hnh2 : 0 ≤ c24Norm b h₂ := c24Norm_nonneg b _
    have hbr : c24Norm b (fun t => p₁.eval t - h₁ t) * (c24Norm b h₂ + c24Norm b (fun t => p₂.eval t - h₂ t)) +
        c24Norm b h₁ * c24Norm b (fun t => p₂.eval t - h₂ t) ≤
        δ * (c24Norm b h₁ + c24Norm b h₂ + 1) := by nlinarith
    have hmul := (hlip p₁ p₂).trans (mul_le_mul_of_nonneg_left hbr (by positivity))
    have hlt_eps : K ^ 2 * (Real.pi ^ 2 / 6) * (δ * (c24Norm b h₁ + c24Norm b h₂ + 1)) < M_norm * δ := by
      dsimp only [M_norm]; nlinarith
    have hMδ : M_norm * δ ≤ ε / 2 := by
      calc M_norm * δ ≤ M_norm * (ε / (2 * M_norm)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
        _ = ε / 2 := by field_simp [hM_pos.ne']
    linarith
  have hpoly : rh.covCoeff 0 (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) =
      fixedEllAnnulusCov a (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) := by
    have h := rh_covCoeff_zero_eq_annulusCovPoly bey rh p₁ p₂
    dsimp only at h
    rw [show weightedEdge a (fun t => p₁.eval t) = weightedEdgePoly a p₁ from rfl,
      show weightedEdge a (fun t => p₂.eval t) = weightedEdgePoly a p₂ from rfl]
    dsimp only [a]
    rw [h, annulusCovPoly_eq_fixedEllAnnulusCov ha.ne']
    congr 1 <;> (funext t; simp [weightedEdgePoly, weightedEdge])
  have htri : ε ≤ |rh.covCoeff 0 (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) -
        rh.covCoeff 0 (weightedEdge a h₁) (weightedEdge a h₂)| +
      |fixedEllAnnulusCov a (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) -
        fixedEllAnnulusCov a (weightedEdge a h₁) (weightedEdge a h₂)| := by
    dsimp only [ε]
    rw [← abs_neg (rh.covCoeff 0 (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) - _)]
    calc |rh.covCoeff 0 (weightedEdge a h₁) (weightedEdge a h₂) -
            fixedEllAnnulusCov a (weightedEdge a h₁) (weightedEdge a h₂)|
        = |-(rh.covCoeff 0 (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) -
              rh.covCoeff 0 (weightedEdge a h₁) (weightedEdge a h₂)) +
            (fixedEllAnnulusCov a (weightedEdge a (fun t => p₁.eval t)) (weightedEdge a (fun t => p₂.eval t)) -
              fixedEllAnnulusCov a (weightedEdge a h₁) (weightedEdge a h₂))| := by rw [hpoly]; ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

/-- **Fixed-`ℓ` Annulus Covariance Identity on All Compactly Supported `C^{24}` Tests Inside `(-a, a)`.** -/
theorem rh_covCoeff_zero_eq_fixedEllAnnulusCov_compact_c24 (bey : BeyTheorem24) {lam : ℝ} {hl : 0 < lam}
    (rh : WeightedRHFixedEllExpansion lam hl) {F G : ℝ → ℝ} (hF : ContDiff ℝ 24 F) (hG : ContDiff ℝ 24 G)
    {a₁ a₂ : ℝ} (ha₁ : a₁ < bohrRawRadius lam) (ha₂ : a₂ < bohrRawRadius lam)
    (hsuppF : ∀ x : ℝ, a₁ ≤ |x| → F x = 0) (hsuppG : ∀ x : ℝ, a₂ ≤ |x| → G x = 0) :
    rh.covCoeff 0 F G = fixedEllAnnulusCov (bohrRawRadius lam) F G := by
  let a := bohrRawRadius lam
  have hF_div : ContDiff ℝ 24 (divWeightedEdge a F) := divWeightedEdge_contDiff ha₁ hF hsuppF
  have hG_div : ContDiff ℝ 24 (divWeightedEdge a G) := divWeightedEdge_contDiff ha₂ hG hsuppG
  have hres := rh_covCoeff_zero_eq_fixedEllAnnulusCov_weighted_c24 bey rh hF_div hG_div
  dsimp only at hres
  rwa [weightedEdge_divWeightedEdge ha₁ hsuppF, weightedEdge_divWeightedEdge ha₂ hsuppG] at hres

end WeightedCovExtension

/-! ### Section 2: Physical Annulus Scaling Limit (`lam ↓ 0`) -/

section PhysicalAnnulusLimit

/-- Finite-`ℓ` trumpet transform `T_{ℓ}(w)(b) = π⁻¹ ∫_0^{π/ℓ} w((1 - cos(ℓ s))/ℓ²) cos(b s) ds`. -/
def physicalTrumpetEll (lam : ℝ) (w : ℝ → ℝ) (b : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ s in (0 : ℝ)..(Real.pi / lam),
    w ((1 - Real.cos (lam * s)) / lam ^ 2) * Real.cos (b * s)

/-- Limiting physical trumpet transform `T(w)(b) = π⁻¹ ∫_{s > 0} w(s²/2) cos(b s) ds`. -/
def physicalTrumpet (w : ℝ → ℝ) (b : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ s in Ioi (0 : ℝ), w (s ^ 2 / 2) * Real.cos (b * s)

/-- Limiting physical annulus covariance `S(w₁, w₂) = ∫_{b > 0} b T(w₁)(b) T(w₂)(b) db`. -/
def physicalAnnulusCoeff (w₁ w₂ : ℝ → ℝ) : ℝ :=
  ∫ b in Ioi (0 : ℝ), b * physicalTrumpet w₁ b * physicalTrumpet w₂ b

/-- Exact angular scaling: `chebFourierCoeff a (w ∘ physicalEnergy q) k = lam * physicalTrumpetEll lam w (k * lam)`. -/
theorem chebFourierCoeff_physical_eq {lam : ℝ} (hl : 0 < lam) (w : ℝ → ℝ) (k : ℕ) :
    chebFourierCoeff (bohrRawRadius lam) (fun x => w (physicalEnergy (canonicalHeatQ lam) x)) k =
      lam * physicalTrumpetEll lam w ((k : ℝ) * lam) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := div_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))))
  have hlog : -Real.log (canonicalHeatQ lam) = lam := by
    unfold canonicalHeatQ; rw [Real.log_exp, neg_neg]
  have hrt : √(1 - canonicalHeatQ lam) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)))).ne'
  have hpe_cos : ∀ θ : ℝ, physicalEnergy (canonicalHeatQ lam) (a * Real.cos θ) = (1 - Real.cos θ) / lam ^ 2 :=
    fun θ => by
      unfold physicalEnergy bohrRawWallScale a bohrRawRadius
      rw [hlog]; field_simp [ha.ne', hl.ne', hrt]
  unfold chebFourierCoeff physicalTrumpetEll
  rw [one_div]
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / lam) (c := lam)
    (fun θ => w ((1 - Real.cos θ) / lam ^ 2) * Real.cos ((k : ℝ) * θ)) hl.ne'
  rw [mul_zero, mul_div_cancel₀ Real.pi hl.ne', smul_eq_mul] at hsub
  have hcongr : (∫ s in (0 : ℝ)..Real.pi / lam,
      w ((1 - Real.cos (lam * s)) / lam ^ 2) * Real.cos ((k : ℝ) * lam * s)) =
      lam⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        w ((1 - Real.cos θ) / lam ^ 2) * Real.cos ((k : ℝ) * θ) := by
    rw [← hsub]; refine intervalIntegral.integral_congr fun s _ => by ring_nf
  change Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
      w (physicalEnergy (canonicalHeatQ lam) (a * Real.cos θ)) * Real.cos ((k : ℝ) * θ) = _
  simp_rw [hpe_cos]
  rw [hcongr]; field_simp [hl.ne', Real.pi_ne_zero]

/-- Elementary quartic Taylor sandwich `0 ≤ u^2 / 2 - (1 - cos u) ≤ u^4 / 24` for `0 ≤ u`. -/
private theorem one_sub_cos_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u ^ 2 / 2 - (1 - Real.cos u) ∧ u ^ 2 / 2 - (1 - Real.cos u) ≤ u ^ 4 / 24 := by
  have h1 : ∀ t, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  have h2 : ∀ t, 0 ≤ t → 0 ≤ t ^ 2 / 2 - (1 - Real.cos t) := fun t ht => by
    let f₂ : ℝ → ℝ := fun s => s ^ 2 / 2 - (1 - Real.cos s)
    have hd : ∀ s, HasDerivAt f₂ (s - Real.sin s) s := fun s => by
      have ha : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        simpa [pow_one] using (hasDerivAt_pow 2 s).div_const 2
      have hb : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s) using 1; ring
      exact ha.sub hb
    have hmono : MonotoneOn f₂ (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd s).deriv]; linarith [h1 s (le_of_lt (by simpa using hs))])
    have h0 := hmono Set.self_mem_Ici ht ht
    simpa [f₂] using h0
  have h3 : ∀ t, 0 ≤ t → t - Real.sin t ≤ t ^ 3 / 6 := fun t ht => by
    let f₃ : ℝ → ℝ := fun s => s ^ 3 / 6 - (s - Real.sin s)
    have hd : ∀ s, HasDerivAt f₃ (s ^ 2 / 2 - (1 - Real.cos s)) s := fun s => by
      have ha : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (s ^ 2 / 2) s := by
        convert (hasDerivAt_pow 3 s).div_const 6 using 1; ring
      have hb : HasDerivAt (fun x : ℝ => x - Real.sin x) (1 - Real.cos s) s :=
        (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
      exact ha.sub hb
    have hmono : MonotoneOn f₃ (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd s).deriv]; exact h2 s (le_of_lt (by simpa using hs)))
    have h0 := hmono Set.self_mem_Ici ht ht
    simp only [f₃, zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero] at h0
    linarith
  refine ⟨h2 u hu, ?_⟩
  let f₄ : ℝ → ℝ := fun s => s ^ 4 / 24 - (s ^ 2 / 2 - (1 - Real.cos s))
  have hd : ∀ s, HasDerivAt f₄ (s ^ 3 / 6 - (s - Real.sin s)) s := fun s => by
    have ha : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (s ^ 3 / 6) s := by
      convert (hasDerivAt_pow 4 s).div_const 24 using 1; ring
    have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - (1 - Real.cos x)) (s - Real.sin s) s := by
      have h2a : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        simpa [pow_one] using (hasDerivAt_pow 2 s).div_const 2
      have h2b : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s) using 1; ring
      exact h2a.sub h2b
    exact ha.sub hb
  have hmono : MonotoneOn f₄ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s).deriv]; linarith [h3 s (le_of_lt (by simpa using hs))])
  have h0 := hmono Set.self_mem_Ici hu hu
  simp only [f₄, zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    zero_div, Real.cos_zero] at h0
  linarith

private theorem one_sub_cos_div_sq_ge {lam s : ℝ} (hl : 0 < lam) (hs0 : 0 ≤ s) (hsπ : lam * s ≤ Real.pi) :
    (2 / Real.pi ^ 2) * s ^ 2 ≤ (1 - Real.cos (lam * s)) / lam ^ 2 := by
  have hhalf : 1 - Real.cos (lam * s) = 2 * Real.sin (lam * s / 2) ^ 2 := by
    have hc := Real.cos_two_mul (lam * s / 2)
    rw [show 2 * (lam * s / 2) = lam * s by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (lam * s / 2)]
  have hj : 2 / Real.pi * (lam * s / 2) ≤ Real.sin (lam * s / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have hsq : (2 / Real.pi * (lam * s / 2)) ^ 2 ≤ Real.sin (lam * s / 2) ^ 2 := by
    have hnn : 0 ≤ 2 / Real.pi * (lam * s / 2) := by positivity
    nlinarith
  rw [hhalf, le_div_iff₀ (sq_pos_of_pos hl)]
  have heq : (2 / Real.pi ^ 2) * s ^ 2 * lam ^ 2 = 2 * (2 / Real.pi * (lam * s / 2)) ^ 2 := by
    field_simp [Real.pi_ne_zero]
  linarith

private theorem physicalTrumpet_compact_and_bounds {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hsupp : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w E = 0) :
    let Smax : ℝ := Real.pi / 2 * √(2 * E₂) + 1
    (0 < Smax) ∧
    (∃ C C' : ℝ, 0 < C ∧ 0 ≤ C' ∧
      (∀ b : ℝ, 0 ≤ b → |physicalTrumpet w b| ≤ C / (1 + b ^ 2)) ∧
      (∀ lam : ℝ, 0 < lam → lam * Smax ≤ Real.pi →
        (∀ b : ℝ, 0 ≤ b → |physicalTrumpetEll lam w b| ≤ C / (1 + b ^ 2)) ∧
        (∀ b : ℝ, |physicalTrumpetEll lam w b - physicalTrumpet w b| ≤ C' * lam ^ 2))) := by
  intro Smax
  have hE₂ : 0 < E₂ := lt_of_lt_of_le hE₁ hE₁₂
  have hSmax_pos : 0 < Smax := by dsimp only [Smax]; positivity
  refine ⟨hSmax_pos, ?_⟩
  have hSmax_gt : Real.pi * √(E₂ / 2) < Smax := by
    dsimp only [Smax]
    have hsq : Real.pi / 2 * √(2 * E₂) = Real.pi * √(E₂ / 2) := by
      have : √(2 * E₂) = 2 * √(E₂ / 2) := by
        rw [show (2 : ℝ) * E₂ = 2 ^ 2 * (E₂ / 2) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq two_pos.le]
      rw [this]; ring
    linarith
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hdw : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw).2.2
  -- Compact bounds on `w`, `w'`, `w''` on `[0, Smax^2 / 2]`
  let Ecap : ℝ := Smax ^ 2 / 2
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := 0) (b := Ecap)).exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := 0) (b := Ecap)).exists_bound_of_continuousOn (hw1.continuous_deriv le_rfl).continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := 0) (b := Ecap)).exists_bound_of_continuousOn (hdw.continuous_deriv le_rfl).continuousOn
  let M0 : ℝ := max B0 0
  let M1 : ℝ := max B1 0
  let M2 : ℝ := max B2 0
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hM1 : 0 ≤ M1 := le_max_right _ _
  have hM2 : 0 ≤ M2 := le_max_right _ _
  -- Exact truncation of `physicalTrumpet` to `[0, Smax]`
  have hw_sq_zero : ∀ s : ℝ, Smax ≤ s → w (s ^ 2 / 2) = 0 := fun s hs => by
    apply hsupp; intro ⟨_, hhi⟩
    have h1 : Real.pi ^ 2 * (E₂ / 2) < s ^ 2 := by
      have hlt : Real.pi * √(E₂ / 2) < s := lt_of_lt_of_le hSmax_gt hs
      have hsq : (Real.pi * √(E₂ / 2)) ^ 2 < s ^ 2 := by
        have hnn : 0 ≤ Real.pi * √(E₂ / 2) := by positivity
        nlinarith
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hπ2 : (4 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  have hT_trunc : ∀ b : ℝ, physicalTrumpet w b =
      Real.pi⁻¹ * ∫ s in (0 : ℝ)..Smax, w (s ^ 2 / 2) * Real.cos (b * s) := fun b => by
    unfold physicalTrumpet; congr 1
    rw [intervalIntegral.integral_of_le hSmax_pos.le, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1; funext s
    by_cases h1 : s ∈ Ioc 0 Smax
    · simp [Set.indicator_of_mem h1, Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from h1.1)]
    · by_cases h2 : s ∈ Ioi (0 : ℝ)
      · have hsge : Smax ≤ s := by
          by_contra hlt; exact h1 ⟨h2, le_of_not_ge hlt⟩
        simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, hw_sq_zero s hsge]
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  -- Exact truncation of `physicalTrumpetEll` to `[0, Smax]`
  have hTell_trunc : ∀ {lam : ℝ}, 0 < lam → lam * Smax ≤ Real.pi → ∀ b : ℝ,
      physicalTrumpetEll lam w b =
        Real.pi⁻¹ * ∫ s in (0 : ℝ)..Smax, w ((1 - Real.cos (lam * s)) / lam ^ 2) * Real.cos (b * s) := by
    intro lam hl hSπ b
    unfold physicalTrumpetEll; congr 1
    have hS_le : Smax ≤ Real.pi / lam := (le_div_iff₀ hl).mpr (by linarith)
    have hc : Continuous (fun s => w ((1 - Real.cos (lam * s)) / lam ^ 2) * Real.cos (b * s)) :=
      (hw.continuous.comp (by fun_prop)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 Smax)
      (hc.intervalIntegrable (μ := volume) Smax (Real.pi / lam))]
    have htail0 : (∫ s in Smax..Real.pi / lam,
        w ((1 - Real.cos (lam * s)) / lam ^ 2) * Real.cos (b * s)) = 0 := by
      rw [intervalIntegral.integral_of_le hS_le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hge := one_sub_cos_div_sq_ge hl (le_trans hSmax_pos.le hs.1.le)
        (by have := (le_div_iff₀ hl).mp hs.2; linarith)
      have hnot : (1 - Real.cos (lam * s)) / lam ^ 2 ∉ Icc E₁ E₂ := by
        intro ⟨_, hhi⟩
        have hlt : Real.pi * √(E₂ / 2) < s := lt_trans hSmax_gt hs.1
        have hsq : (Real.pi * √(E₂ / 2)) ^ 2 < s ^ 2 := by
          have hnn : 0 ≤ Real.pi * √(E₂ / 2) := by positivity
          nlinarith
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
        have hgt : E₂ < (2 / Real.pi ^ 2) * s ^ 2 := by
          have := mul_lt_mul_of_pos_left hsq (show 0 < 2 / Real.pi ^ 2 by positivity)
          have hcancel : 2 / Real.pi ^ 2 * (Real.pi ^ 2 * (E₂ / 2)) = E₂ := by
            field_simp [Real.pi_ne_zero]
          linarith
        linarith
      rw [hsupp _ hnot, zero_mul]
    rw [htail0, add_zero]
  -- Derivative vanishing at `0` and `Smax` for `w` composed with an argument outside `[E₁, E₂]`
  have hw_zero_nbhd : ∀ E : ℝ, (E < E₁ ∨ E₂ < E) → w E = 0 ∧ deriv w E = 0 := fun E hE => by
    have hopen : IsOpen {t : ℝ | t < E₁ ∨ E₂ < t} :=
      (isOpen_Iio (a := E₁)).union (isOpen_Ioi (a := E₂))
    have hev : w =ᶠ[𝓝 E] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hE) fun t ht => hsupp t fun hIcc => by
        rcases ht with hlt | hgt <;> linarith [hIcc.1, hIcc.2]
    exact ⟨hev.self_of_nhds, (hasDerivAt_const E (0 : ℝ)).congr_of_eventuallyEq hev |>.deriv⟩
  let C : ℝ := Real.pi⁻¹ * Smax * (M0 + M1 + Smax ^ 2 * M2) + 1
  let C' : ℝ := Real.pi⁻¹ * Smax * M1 * (Smax ^ 4 / 24)
  refine ⟨C, C', by positivity, by positivity, ?_, ?_⟩
  · -- Decay of `physicalTrumpet w b`
    intro b hb
    rw [hT_trunc b]
    let g : ℝ → ℝ := fun s => w (s ^ 2 / 2)
    have hg : ContDiff ℝ 2 g := hw.comp ((contDiff_id.pow 2).div_const 2)
    have hg_bd : ∀ s ∈ Icc (0 : ℝ) Smax, |g s| ≤ M0 := fun s hs =>
      (hB0 (s ^ 2 / 2) ⟨by positivity, by dsimp only [Ecap]; nlinarith [hs.1, hs.2]⟩).trans (le_max_left _ _)
    have h0_le : |∫ s in (0 : ℝ)..Smax, g s * Real.cos (b * s)| ≤ Smax * M0 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Smax)
        (f := fun s => g s * Real.cos (b * s)) (C := M0)
        fun s hs => by
          rw [uIoc_of_le hSmax_pos.le] at hs
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hg_bd s ⟨hs.1.le, hs.2⟩)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hSmax_pos] at h; linarith
    have hdg : ∀ s, HasDerivAt g (s * deriv w (s ^ 2 / 2)) s := fun s => by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by simpa [pow_one] using (hasDerivAt_pow 2 s).div_const 2
      convert ((hw1.differentiable one_ne_zero (s ^ 2 / 2)).hasDerivAt).comp s ha using 1; ring
    have hdg_fun : deriv g = fun s => s * deriv w (s ^ 2 / 2) := funext fun s => (hdg s).deriv
    have hddg : ∀ s, HasDerivAt (deriv g) (deriv w (s ^ 2 / 2) + s ^ 2 * deriv (deriv w) (s ^ 2 / 2)) s := fun s => by
      rw [hdg_fun]
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by simpa [pow_one] using (hasDerivAt_pow 2 s).div_const 2
      have hb' := ((hdw.differentiable one_ne_zero (s ^ 2 / 2)).hasDerivAt).comp s ha
      convert (hasDerivAt_id s).mul hb' using 1
      simp only [Function.comp_apply, id_eq]; ring
    have h2_le : b ^ 2 * |∫ s in (0 : ℝ)..Smax, g s * Real.cos (b * s)| ≤ Smax * (M1 + Smax ^ 2 * M2) := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp; positivity
      · have hS_gt : E₂ < Smax ^ 2 / 2 := by
          have hsq : (Real.pi * √(E₂ / 2)) ^ 2 < Smax ^ 2 := by
            have hnn : 0 ≤ Real.pi * √(E₂ / 2) := by positivity
            nlinarith [hSmax_gt]
          rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
          have hπ2 : (4 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          nlinarith
        have hzero0 := hw_zero_nbhd 0 (Or.inl hE₁)
        have hzeroS := hw_zero_nbhd (Smax ^ 2 / 2) (Or.inr hS_gt)
        have hibp := cos_integral_ibp2 hb_pos.ne' hg
          (by dsimp only [g]; rw [hzeroS.1, zero_mul])
          (by rw [hdg_fun]; simp)
          (by rw [hdg_fun]; dsimp only; rw [hzeroS.2, mul_zero])
        rw [hibp, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hb_pos))]
        have hcancel_b : b ^ 2 * (1 / b ^ 2 * |∫ t in (0 : ℝ)..Smax, deriv (deriv g) t * Real.cos (b * t)|) =
            |∫ t in (0 : ℝ)..Smax, deriv (deriv g) t * Real.cos (b * t)| := by field_simp [hb_pos.ne']
        rw [hcancel_b]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Smax)
          (f := fun t => deriv (deriv g) t * Real.cos (b * t)) (C := M1 + Smax ^ 2 * M2) fun s hs => by
          rw [uIoc_of_le hSmax_pos.le] at hs
          have hE_mem : s ^ 2 / 2 ∈ Icc (0 : ℝ) Ecap := ⟨by positivity, by dsimp only [Ecap]; nlinarith [hs.1, hs.2]⟩
          rw [Real.norm_eq_abs, abs_mul, (hddg s).deriv]
          refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
          have h1 : |deriv w (s ^ 2 / 2)| ≤ M1 := (hB1 _ hE_mem).trans (le_max_left _ _)
          have h2 : |s ^ 2 * deriv (deriv w) (s ^ 2 / 2)| ≤ Smax ^ 2 * M2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
            exact mul_le_mul (by nlinarith [hs.1, hs.2]) ((hB2 _ hE_mem).trans (le_max_left _ _)) (abs_nonneg _) (sq_nonneg Smax)
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hSmax_pos] at h; linarith
    rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), le_div_iff₀ (by positivity)]
    have hcomb : (1 + b ^ 2) * |∫ s in (0 : ℝ)..Smax, g s * Real.cos (b * s)| ≤
        Smax * (M0 + M1 + Smax ^ 2 * M2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr Real.pi_pos).le
    dsimp only [C]; linarith
  · -- Uniform decay and uniform convergence of `physicalTrumpetEll`
    intro lam hl hSπ
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [hTell_trunc hl hSπ b]
      let φ : ℝ → ℝ := fun s => (1 - Real.cos (lam * s)) / lam ^ 2
      let g : ℝ → ℝ := fun s => w (φ s)
      have hφ_cd : ContDiff ℝ 2 φ := ((contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _)
      have hg : ContDiff ℝ 2 g := hw.comp hφ_cd
      have hφ_mem : ∀ s ∈ Icc (0 : ℝ) Smax, φ s ∈ Icc (0 : ℝ) Ecap := fun s hs => by
        have htb := one_sub_cos_taylor_bounds (mul_nonneg hl.le hs.1)
        refine ⟨div_nonneg (by linarith [Real.cos_le_one (lam * s)]) (sq_nonneg lam), ?_⟩
        have hle : φ s ≤ s ^ 2 / 2 := by
          dsimp only [φ]; rw [div_le_iff₀ (sq_pos_of_pos hl)]
          have : (lam * s) ^ 2 / 2 = s ^ 2 / 2 * lam ^ 2 := by ring
          linarith [htb.1]
        exact hle.trans (by dsimp only [Ecap]; nlinarith [hs.1, hs.2])
      have h0_le : |∫ s in (0 : ℝ)..Smax, g s * Real.cos (b * s)| ≤ Smax * M0 := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Smax)
          (f := fun s => g s * Real.cos (b * s)) (C := M0)
          fun s hs => by
            rw [uIoc_of_le hSmax_pos.le] at hs
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
              ((hB0 _ (hφ_mem s ⟨hs.1.le, hs.2⟩)).trans (le_max_left _ _))
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hSmax_pos] at h; linarith
      have hφ_d : ∀ s, HasDerivAt φ (Real.sin (lam * s) / lam) s := fun s => by
        have h1 := ((hasDerivAt_const s (1 : ℝ)).sub
          ((Real.hasDerivAt_cos (lam * s)).comp s ((hasDerivAt_id s).const_mul lam))).div_const (lam ^ 2)
        convert h1 using 1; field_simp [hl.ne']; ring
      have hdg : ∀ s, HasDerivAt g ((Real.sin (lam * s) / lam) * deriv w (φ s)) s := fun s => by
        convert ((hw1.differentiable one_ne_zero (φ s)).hasDerivAt).comp s (hφ_d s) using 1; ring
      have hdg_fun : deriv g = fun s => (Real.sin (lam * s) / lam) * deriv w (φ s) :=
        funext fun s => (hdg s).deriv
      have hddg : ∀ s, HasDerivAt (deriv g)
          (Real.cos (lam * s) * deriv w (φ s) + (Real.sin (lam * s) / lam) ^ 2 * deriv (deriv w) (φ s)) s :=
        fun s => by
          rw [hdg_fun]
          have ha : HasDerivAt (fun t => Real.sin (lam * t) / lam) (Real.cos (lam * s)) s := by
            have h1 := ((Real.hasDerivAt_sin (lam * s)).comp s ((hasDerivAt_id s).const_mul lam)).div_const lam
            convert h1 using 1; field_simp [hl.ne']
          have hb' := ((hdw.differentiable one_ne_zero (φ s)).hasDerivAt).comp s (hφ_d s)
          convert ha.mul hb' using 1
          simp only [Function.comp_apply]; ring
      have h2_le : b ^ 2 * |∫ s in (0 : ℝ)..Smax, g s * Real.cos (b * s)| ≤ Smax * (M1 + Smax ^ 2 * M2) := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp; positivity
        · have hS_gt : E₂ < φ Smax := by
            have hge := one_sub_cos_div_sq_ge hl hSmax_pos.le hSπ
            have hsq : (Real.pi * √(E₂ / 2)) ^ 2 < Smax ^ 2 := by
              have hnn : 0 ≤ Real.pi * √(E₂ / 2) := by positivity
              nlinarith [hSmax_gt]
            rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
            have hgt : E₂ < (2 / Real.pi ^ 2) * Smax ^ 2 := by
              have := mul_lt_mul_of_pos_left hsq (show 0 < 2 / Real.pi ^ 2 by positivity)
              have hc : 2 / Real.pi ^ 2 * (Real.pi ^ 2 * (E₂ / 2)) = E₂ := by field_simp [Real.pi_ne_zero]
              linarith
            exact lt_of_lt_of_le hgt hge
          have hzeroS := hw_zero_nbhd (φ Smax) (Or.inr hS_gt)
          have hibp := cos_integral_ibp2 hb_pos.ne' hg
            (by dsimp only [g]; rw [hzeroS.1, zero_mul])
            (by rw [hdg_fun]; simp)
            (by rw [hdg_fun]; dsimp only; rw [hzeroS.2, mul_zero])
          rw [hibp, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hb_pos))]
          have hcancel_b : b ^ 2 * (1 / b ^ 2 * |∫ t in (0 : ℝ)..Smax, deriv (deriv g) t * Real.cos (b * t)|) =
              |∫ t in (0 : ℝ)..Smax, deriv (deriv g) t * Real.cos (b * t)| := by field_simp [hb_pos.ne']
          rw [hcancel_b]
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Smax)
            (f := fun t => deriv (deriv g) t * Real.cos (b * t)) (C := M1 + Smax ^ 2 * M2) fun s hs => by
            rw [uIoc_of_le hSmax_pos.le] at hs
            have hmem := hφ_mem s ⟨hs.1.le, hs.2⟩
            rw [Real.norm_eq_abs, abs_mul, (hddg s).deriv]
            refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
            have hsin_le : |Real.sin (lam * s) / lam| ≤ Smax := by
              rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
              exact (Real.abs_sin_le_abs).trans (by rw [abs_of_nonneg (mul_nonneg hl.le hs.1.le)]; nlinarith [hs.2])
            have h1 : |Real.cos (lam * s) * deriv w (φ s)| ≤ M1 := by
              rw [abs_mul]
              exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ((hB1 _ hmem).trans (le_max_left _ _))
            have h2 : |(Real.sin (lam * s) / lam) ^ 2 * deriv (deriv w) (φ s)| ≤ Smax ^ 2 * M2 := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              have hsq : (Real.sin (lam * s) / lam) ^ 2 ≤ Smax ^ 2 :=
                sq_le_sq.mpr (by rw [abs_of_pos hSmax_pos]; exact hsin_le)
              exact mul_le_mul hsq ((hB2 _ hmem).trans (le_max_left _ _)) (abs_nonneg _) (sq_nonneg Smax)
            exact (abs_add_le _ _).trans (add_le_add h1 h2)
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos hSmax_pos] at h; linarith
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), le_div_iff₀ (by positivity)]
      have hcomb : (1 + b ^ 2) * |∫ s in (0 : ℝ)..Smax, g s * Real.cos (b * s)| ≤
          Smax * (M0 + M1 + Smax ^ 2 * M2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr Real.pi_pos).le
      dsimp only [C]; linarith
    · -- Uniform difference bound `|T_ell(b) - T(b)| ≤ C' * lam^2`
      intro b
      rw [hTell_trunc hl hSπ b, hT_trunc b, ← mul_sub]
      have hi1 : IntervalIntegrable (fun s => w ((1 - Real.cos (lam * s)) / lam ^ 2) * Real.cos (b * s)) volume 0 Smax :=
        ((hw.continuous.comp (by fun_prop)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Smax
      have hi2 : IntervalIntegrable (fun s => w (s ^ 2 / 2) * Real.cos (b * s)) volume 0 Smax :=
        ((hw.continuous.comp (by fun_prop)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Smax
      rw [← intervalIntegral.integral_sub hi1 hi2, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      have hpt : ∀ s ∈ uIoc (0 : ℝ) Smax,
          ‖w ((1 - Real.cos (lam * s)) / lam ^ 2) * Real.cos (b * s) - w (s ^ 2 / 2) * Real.cos (b * s)‖ ≤
            M1 * (Smax ^ 4 / 24) * lam ^ 2 := by
        intro s hs
        rw [uIoc_of_le hSmax_pos.le] at hs
        have htb := one_sub_cos_taylor_bounds (mul_nonneg hl.le hs.1.le)
        set x := (1 - Real.cos (lam * s)) / lam ^ 2
        set y := s ^ 2 / 2
        have hxy : x ≤ y := by
          dsimp only [x, y]; rw [div_le_iff₀ (sq_pos_of_pos hl)]
          have : (lam * s) ^ 2 / 2 = s ^ 2 / 2 * lam ^ 2 := by ring
          linarith [htb.1]
        have hdiff : y - x ≤ (Smax ^ 4 / 24) * lam ^ 2 := by
          have h1 : (y - x) * lam ^ 2 = (lam * s) ^ 2 / 2 - (1 - Real.cos (lam * s)) := by
            dsimp only [x, y]; field_simp [hl.ne']
          have h2 : (lam * s) ^ 4 / 24 ≤ (Smax ^ 4 / 24) * lam ^ 4 := by
            have hs4 : s ^ 4 ≤ Smax ^ 4 := pow_le_pow_left₀ hs.1.le hs.2 4
            have : (lam * s) ^ 4 = s ^ 4 * lam ^ 4 := by ring
            nlinarith [pow_nonneg hl.le 4]
          have h3 : (y - x) * lam ^ 2 ≤ (Smax ^ 4 / 24) * lam ^ 2 * lam ^ 2 := by
            nlinarith [htb.2, h1, h2]
          exact le_of_mul_le_mul_right h3 (sq_pos_of_pos hl)
        have hmvt : |w y - w x| ≤ M1 * (y - x) := by
          have hsub_mem : Icc x y ⊆ Icc (0 : ℝ) Ecap := fun t ht =>
            ⟨(div_nonneg (by linarith [Real.cos_le_one (lam * s)]) (sq_nonneg lam)).trans ht.1,
             ht.2.trans (by dsimp only [Ecap, y]; nlinarith [hs.1, hs.2])⟩
          have h := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le (f := w) (C := M1)
            (fun t _ => hw1.differentiable one_ne_zero t)
            (fun t ht => (hB1 t (hsub_mem ht)).trans (le_max_left B1 0))
            (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
          simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using h
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_sub_comm]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
          (hmvt.trans (mul_le_mul_of_nonneg_left hdiff hM1) |>.trans_eq (by ring))
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hSmax_pos] at hint
      calc Real.pi⁻¹ * |∫ s in (0 : ℝ)..Smax,
              (w ((1 - Real.cos (lam * s)) / lam ^ 2) * Real.cos (b * s) - w (s ^ 2 / 2) * Real.cos (b * s))|
          ≤ Real.pi⁻¹ * (M1 * (Smax ^ 4 / 24) * lam ^ 2 * Smax) :=
            mul_le_mul_of_nonneg_left hint (inv_pos.mpr Real.pi_pos).le
        _ = C' * lam ^ 2 := by dsimp only [C']; ring

private theorem physicalTrumpet_continuous {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    {w : ℝ → ℝ} (hw : Continuous w) (hsupp : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w E = 0) :
    Continuous (physicalTrumpet w) := by
  have hE₂ : 0 < E₂ := lt_of_lt_of_le hE₁ hE₁₂
  let Smax : ℝ := Real.pi / 2 * √(2 * E₂) + 1
  have hSmax_pos : 0 < Smax := by dsimp only [Smax]; positivity
  have hSmax_gt : √(2 * E₂) < Smax := by
    dsimp only [Smax]; nlinarith [Real.pi_gt_three, Real.sqrt_nonneg (2 * E₂)]
  have htrunc : ∀ b, physicalTrumpet w b =
      Real.pi⁻¹ * ∫ s in (0 : ℝ)..Smax, w (s ^ 2 / 2) * Real.cos (b * s) := fun b => by
    unfold physicalTrumpet; congr 1
    rw [intervalIntegral.integral_of_le hSmax_pos.le, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1; funext s
    by_cases h1 : s ∈ Ioc 0 Smax
    · simp [Set.indicator_of_mem h1, Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from h1.1)]
    · by_cases h2 : s ∈ Ioi (0 : ℝ)
      · have hsge : Smax ≤ s := by by_contra hlt; exact h1 ⟨h2, le_of_not_ge hlt⟩
        have hgt : 2 * E₂ < s ^ 2 := by
          have hlt : √(2 * E₂) < s := lt_of_lt_of_le hSmax_gt hsge
          have hsq : (√(2 * E₂)) ^ 2 < s ^ 2 := by
            have hnn : 0 ≤ √(2 * E₂) := Real.sqrt_nonneg _
            nlinarith
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have hw0 : w (s ^ 2 / 2) = 0 := hsupp _ fun hIcc => by linarith [hIcc.2]
        simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, hw0]
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [show physicalTrumpet w = fun b => Real.pi⁻¹ * ∫ s in (0 : ℝ)..Smax, w (s ^ 2 / 2) * Real.cos (b * s) from funext htrunc]
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]
  intro b₀
  obtain ⟨Bw, hBw⟩ := (isCompact_Icc (a := 0) (b := Smax)).exists_bound_of_continuousOn
    (hw.comp (by fun_prop : Continuous fun s : ℝ => s ^ 2 / 2)).continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max Bw 0)
    (Eventually.of_forall fun b => ((hw.comp (by fun_prop)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun b => ae_of_all _ fun s hs => by
      rw [uIoc_of_le hSmax_pos.le] at hs
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
        ((hBw s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ _)))
    intervalIntegrable_const
    (ae_of_all _ fun s _ => (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousAt)

private theorem integrableOn_inv_cube {B : ℝ} (hB : 0 < B) :
    IntegrableOn (fun b : ℝ => (1 : ℝ) / b ^ 3) (Ioi B) volume ∧
      (∫ b in Ioi B, (1 : ℝ) / b ^ 3) = 1 / (2 * B ^ 2) := by
  have hint := integrableOn_Ioi_rpow_of_lt (c := B) (a := (-3 : ℝ)) (by norm_num) hB
  have hval := integral_Ioi_rpow_of_lt (c := B) (a := (-3 : ℝ)) (by norm_num) hB
  have heq : EqOn (fun b : ℝ => b ^ (-3 : ℝ)) (fun b : ℝ => (1 : ℝ) / b ^ 3) (Ioi B) := fun b hb => by
    have hb0 : 0 < b := lt_trans hB hb
    dsimp only
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb0.le, Real.rpow_natCast, one_div]
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, hval]
  have hneg : (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) := by norm_num
  rw [hneg, Real.rpow_neg hB.le, Real.rpow_natCast]
  field_simp [hB.ne']; ring

/-- **Physical Annulus Limit of `fixedEllAnnulusCov` (`lam ↓ 0`):**
For arbitrary compactly supported `ContDiff ℝ 2` tests `w₁, w₂` supported in `[E₁, E₂] ⊂ (0, ∞)`,
`fixedEllAnnulusCov (bohrRawRadius lam) (w₁ ∘ physicalEnergy q) (w₂ ∘ physicalEnergy q) → physicalAnnulusCoeff w₁ w₂`. -/
theorem tendsto_fixedEllAnnulusCov_physical {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂)
    (hsupp₁ : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w₁ E = 0) (hsupp₂ : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w₂ E = 0) :
    Tendsto (fun lam : ℝ =>
        fixedEllAnnulusCov (bohrRawRadius lam)
          (fun x => w₁ (physicalEnergy (canonicalHeatQ lam) x))
          (fun x => w₂ (physicalEnergy (canonicalHeatQ lam) x)))
      (𝓝[>] 0) (𝓝 (physicalAnnulusCoeff w₁ w₂)) := by
  obtain ⟨hSmax_pos, C₁, C₁', hC₁, hC₁', hT₁_bd, hT₁_ell⟩ :=
    physicalTrumpet_compact_and_bounds hE₁ hE₁₂ hw₁ hsupp₁
  obtain ⟨_, C₂, C₂', hC₂, hC₂', hT₂_bd, hT₂_ell⟩ :=
    physicalTrumpet_compact_and_bounds hE₁ hE₁₂ hw₂ hsupp₂
  let Smax : ℝ := Real.pi / 2 * √(2 * E₂) + 1
  let H : ℝ → ℝ := fun b => b * physicalTrumpet w₁ b * physicalTrumpet w₂ b
  let Hell : ℝ → ℝ → ℝ := fun lam b => b * physicalTrumpetEll lam w₁ b * physicalTrumpetEll lam w₂ b
  have hH_cont : Continuous H :=
    (continuous_id.mul (physicalTrumpet_continuous hE₁ hE₁₂ hw₁.continuous hsupp₁)).mul
      (physicalTrumpet_continuous hE₁ hE₁₂ hw₂.continuous hsupp₂)
  have hH_decay : ∀ b : ℝ, 0 < b → |H b| ≤ (C₁ * C₂) * (1 / b ^ 3) := fun b hb => by
    dsimp only [H]; rw [abs_mul, abs_mul, abs_of_pos hb]
    have h1 := hT₁_bd b hb.le
    have h2 := hT₂_bd b hb.le
    calc b * |physicalTrumpet w₁ b| * |physicalTrumpet w₂ b|
        ≤ b * (C₁ / (1 + b ^ 2)) * (C₂ / (1 + b ^ 2)) := by gcongr
      _ = (C₁ * C₂) * (b / (1 + b ^ 2) ^ 2) := by field_simp [show (1 + b ^ 2 : ℝ) ≠ 0 by positivity]
      _ ≤ (C₁ * C₂) * (1 / b ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (pow_pos hb 3)]
          nlinarith [sq_nonneg (b ^ 2)]
  have hH_int_Ioi : IntegrableOn H (Ioi (0 : ℝ)) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext b; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro h; rcases le_or_gt b 1 with h1 | h1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr h1
      · rintro (⟨h1, _⟩ | h1) <;> linarith
    rw [hsplit]
    refine IntegrableOn.union (hH_cont.integrableOn_Ioc) ?_
    obtain ⟨hi, _⟩ := integrableOn_inv_cube zero_lt_one
    refine (hi.const_mul (C₁ * C₂)).mono' (hH_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    rw [Real.norm_eq_abs]; exact hH_decay b (lt_trans zero_lt_one hb)
  -- Express `fixedEllAnnulusCov` in terms of `Hell`
  have hcov_eq : ∀ {lam : ℝ}, 0 < lam →
      fixedEllAnnulusCov (bohrRawRadius lam)
        (fun x => w₁ (physicalEnergy (canonicalHeatQ lam) x))
        (fun x => w₂ (physicalEnergy (canonicalHeatQ lam) x)) =
      ∑' k : ℕ, lam * Hell lam ((k : ℝ) * lam) := fun {lam} hl => by
    unfold fixedEllAnnulusCov
    refine tsum_congr fun k => ?_
    rw [chebFourierCoeff_physical_eq hl w₁ k, chebFourierCoeff_physical_eq hl w₂ k]
    dsimp only [Hell]; ring
  -- `ε-δ` proof of convergence via cutoff `B`, uniform `Hell → H`, and Riemann sum
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose `B ≥ 2` so that `C₁ * C₂ / (2 * (B - 1)^2) < ε / 5`
  let B : ℝ := max 2 (√(5 * (C₁ * C₂) / ε) + 2)
  have hB_ge2 : 2 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hB1_pos : 0 < B - 1 := by linarith
  have htail_small : C₁ * C₂ / (2 * (B - 1) ^ 2) < ε / 5 := by
    have hgt : √(5 * (C₁ * C₂) / ε) < B - 1 := by
      have := le_max_right 2 (√(5 * (C₁ * C₂) / ε) + 2)
      linarith
    have hsq : 5 * (C₁ * C₂) / ε < (B - 1) ^ 2 := by
      have h : (√(5 * (C₁ * C₂) / ε)) ^ 2 < (B - 1) ^ 2 := by
        have hnn : 0 ≤ √(5 * (C₁ * C₂) / ε) := Real.sqrt_nonneg _
        nlinarith [hgt]
      rwa [Real.sq_sqrt (by positivity)] at h
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hmul := (div_lt_iff₀ hε).mp hsq
    nlinarith
  -- Uniform continuity of `H` on `[0, B + 1]`
  have huc : UniformContinuousOn H (Icc 0 (B + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hH_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := huc (ε / (5 * (B + 1))) (by positivity)
  -- Bound `H` on `[0, B + 1]`
  obtain ⟨BH, hBH⟩ := (isCompact_Icc (a := 0) (b := B + 1)).exists_bound_of_continuousOn hH_cont.continuousOn
  let MH : ℝ := max BH 0 + 1
  have hMH_pos : 0 < MH := by dsimp only [MH]; positivity
  -- Uniform difference constant `Kdiff` for `|Hell lam b - H b| ≤ Kdiff * lam^2` on `[0, B + 1]`
  let Kdiff : ℝ := (B + 1) * (C₁' * C₂ + C₁ * C₂') + 1
  have hKdiff_pos : 0 < Kdiff := by dsimp only [Kdiff]; positivity
  -- Threshold `δ > 0` for `lam`
  let δ : ℝ := min (min (min (Real.pi / Smax) 1) (min δ_uc (ε / (5 * MH))))
    (√(ε / (5 * (B + 1) * Kdiff)))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min (lt_min (div_pos Real.pi_pos hSmax_pos) zero_lt_one)
      (lt_min hδ_uc_pos (div_pos hε (by positivity)))) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ_pos)] with lam hl hlam_lt
  have hl' : 0 < lam := hl
  have hSπ : lam * Smax ≤ Real.pi := by
    have h1 : lam < Real.pi / Smax := lt_of_lt_of_le hlam_lt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    exact ((lt_div_iff₀ hSmax_pos).mp h1).le
  have hlam1 : lam < 1 := lt_of_lt_of_le hlam_lt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hlam_uc : lam < δ_uc := lt_of_lt_of_le hlam_lt (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hlam_MH : lam * MH < ε / 5 := by
    have h1 : lam < ε / (5 * MH) := lt_of_lt_of_le hlam_lt (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have := (lt_div_iff₀ (show 0 < 5 * MH by positivity)).mp h1
    linarith
  have hlam_diff : (B + 1) * Kdiff * lam ^ 2 < ε / 5 := by
    have h1 : lam < √(ε / (5 * (B + 1) * Kdiff)) := lt_of_lt_of_le hlam_lt (min_le_right _ _)
    have hsq : lam ^ 2 < ε / (5 * (B + 1) * Kdiff) := by
      have h : lam ^ 2 < (√(ε / (5 * (B + 1) * Kdiff))) ^ 2 := by nlinarith [hl', h1]
      rwa [Real.sq_sqrt (by positivity)] at h
    have := (lt_div_iff₀ (show 0 < 5 * (B + 1) * Kdiff by positivity)).mp hsq
    linarith
  obtain ⟨hT₁_bd_ell, hT₁_diff⟩ := hT₁_ell lam hl' hSπ
  obtain ⟨hT₂_bd_ell, hT₂_diff⟩ := hT₂_ell lam hl' hSπ
  -- Decay of `Hell lam b`
  have hHell_decay : ∀ b : ℝ, 0 < b → |Hell lam b| ≤ (C₁ * C₂) * (1 / b ^ 3) := fun b hb => by
    dsimp only [Hell]; rw [abs_mul, abs_mul, abs_of_pos hb]
    calc b * |physicalTrumpetEll lam w₁ b| * |physicalTrumpetEll lam w₂ b|
        ≤ b * (C₁ / (1 + b ^ 2)) * (C₂ / (1 + b ^ 2)) := by gcongr; exact hT₁_bd_ell b hb.le; exact hT₂_bd_ell b hb.le
      _ = (C₁ * C₂) * (b / (1 + b ^ 2) ^ 2) := by field_simp [show (1 + b ^ 2 : ℝ) ≠ 0 by positivity]
      _ ≤ (C₁ * C₂) * (1 / b ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (pow_pos hb 3)]; nlinarith [sq_nonneg (b ^ 2)]
  -- Difference `|Hell lam b - H b| ≤ Kdiff * lam^2` on `[0, B + 1]`
  have hHell_diff : ∀ b ∈ Icc (0 : ℝ) (B + 1), |Hell lam b - H b| ≤ Kdiff * lam ^ 2 := fun b hb => by
    have hsplit : Hell lam b - H b =
        b * ((physicalTrumpetEll lam w₁ b - physicalTrumpet w₁ b) * physicalTrumpetEll lam w₂ b +
          physicalTrumpet w₁ b * (physicalTrumpetEll lam w₂ b - physicalTrumpet w₂ b)) := by
      dsimp only [Hell, H]; ring
    rw [hsplit, abs_mul, abs_of_nonneg hb.1]
    have h1 : |physicalTrumpetEll lam w₂ b| ≤ C₂ :=
      (hT₂_bd_ell b hb.1).trans (div_le_self hC₂.le (by nlinarith))
    have h2 : |physicalTrumpet w₁ b| ≤ C₁ :=
      (hT₁_bd b hb.1).trans (div_le_self hC₁.le (by nlinarith))
    have h3 : |(physicalTrumpetEll lam w₁ b - physicalTrumpet w₁ b) * physicalTrumpetEll lam w₂ b +
        physicalTrumpet w₁ b * (physicalTrumpetEll lam w₂ b - physicalTrumpet w₂ b)| ≤
        (C₁' * C₂ + C₁ * C₂') * lam ^ 2 := by
      have htri := abs_add_le
        ((physicalTrumpetEll lam w₁ b - physicalTrumpet w₁ b) * physicalTrumpetEll lam w₂ b)
        (physicalTrumpet w₁ b * (physicalTrumpetEll lam w₂ b - physicalTrumpet w₂ b))
      simp only [abs_mul] at htri
      calc _ ≤ |physicalTrumpetEll lam w₁ b - physicalTrumpet w₁ b| * |physicalTrumpetEll lam w₂ b| +
            |physicalTrumpet w₁ b| * |physicalTrumpetEll lam w₂ b - physicalTrumpet w₂ b| := htri
        _ ≤ (C₁' * lam ^ 2) * C₂ + C₁ * (C₂' * lam ^ 2) :=
            add_le_add (mul_le_mul (hT₁_diff b) h1 (abs_nonneg _) (by positivity))
              (mul_le_mul h2 (hT₂_diff b) (abs_nonneg _) hC₁.le)
        _ = (C₁' * C₂ + C₁ * C₂') * lam ^ 2 := by ring
    calc b * _ ≤ (B + 1) * ((C₁' * C₂ + C₁ * C₂') * lam ^ 2) :=
          mul_le_mul hb.2 h3 (abs_nonneg _) (by positivity)
      _ ≤ Kdiff * lam ^ 2 := by dsimp only [Kdiff]; nlinarith [sq_nonneg lam]
  -- Discrete cutoff `N := ⌈B / lam⌉₊` so `B ≤ N * lam < B + lam < B + 1`
  let N : ℕ := Nat.ceil (B / lam)
  have hBN : B ≤ (N : ℝ) * lam := (div_le_iff₀ hl').mp (Nat.le_ceil (B / lam))
  have hN_pos : 1 ≤ N := by
    have h0 : 0 < B / lam := div_pos hB_pos hl'
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr h0)
  have hNlam_lt : (N : ℝ) * lam < B + lam := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ B / lam by positivity)
    have hmul := mul_lt_mul_of_pos_right hlt hl'
    rw [add_mul, one_mul, div_mul_cancel₀ B hl'.ne'] at hmul
    exact hmul
  have hNlam_le : (N : ℝ) * lam ≤ B + 1 := by linarith
  -- Summability of `lam * Hell lam (k * lam)`
  have hsum_ell : Summable (fun k : ℕ => lam * Hell lam ((k : ℝ) * lam)) := by
    refine Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left (C₁ * C₂ / lam ^ 2)) fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Hell]
    · have hk_pos : (0 : ℝ) < k := by positivity
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl']
      calc lam * |Hell lam ((k : ℝ) * lam)|
          ≤ lam * ((C₁ * C₂) * (1 / ((k : ℝ) * lam) ^ 3)) :=
            mul_le_mul_of_nonneg_left (hHell_decay _ (mul_pos hk_pos hl')) hl'.le
        _ = (C₁ * C₂ / lam ^ 2) * (1 / (k : ℝ) ^ 3) := by field_simp [hl'.ne', hk_pos.ne']
        _ ≤ (C₁ * C₂ / lam ^ 2) * (1 / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (by nlinarith)) (by positivity)
  -- Split `∑' k, lam * Hell` at `N`, and `∫_{b > 0} H` at `N * lam`
  have htsum_split : (∑' k : ℕ, lam * Hell lam ((k : ℝ) * lam)) =
      (∑ k ∈ Finset.range N, lam * Hell lam ((k : ℝ) * lam)) +
      (∑' m : ℕ, lam * Hell lam (((m + N : ℕ) : ℝ) * lam)) :=
    (hsum_ell.sum_add_tsum_nat_add N).symm
  have hint_split : physicalAnnulusCoeff w₁ w₂ =
      (∫ b in (0 : ℝ)..((N : ℝ) * lam), H b) + (∫ b in Ioi ((N : ℝ) * lam), H b) := by
    unfold physicalAnnulusCoeff
    change (∫ b in Ioi (0 : ℝ), H b) = _
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (N : ℝ) * lam)]
    have hdisj : Disjoint (Ioc (0 : ℝ) ((N : ℝ) * lam)) (Ioi ((N : ℝ) * lam)) :=
      Set.disjoint_left.mpr fun b hb1 hb2 => not_lt_of_ge hb1.2 hb2
    have hunion : Ioc (0 : ℝ) ((N : ℝ) * lam) ∪ Ioi ((N : ℝ) * lam) = Ioi (0 : ℝ) := by
      ext b; simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h2); exact h1; exact lt_trans (by positivity) h2
      · intro h0; rcases le_or_gt b ((N : ℝ) * lam) with hle | hgt
        · exact Or.inl ⟨h0, hle⟩
        · exact Or.inr hgt
    rw [← setIntegral_union hdisj measurableSet_Ioi
      (hH_int_Ioi.mono_set fun b hb => hb.1)
      (hH_int_Ioi.mono_set fun b hb => lt_trans (show (0 : ℝ) < (N : ℝ) * lam by positivity) hb), hunion]
  -- Piece 1: Discrete tail `< ε / 5`
  have hpiece1 : |∑' m : ℕ, lam * Hell lam (((m + N : ℕ) : ℝ) * lam)| < ε / 5 := by
    have hsum_tail := (summable_nat_add_iff N).mpr hsum_ell
    have hint_inv := integrableOn_inv_cube hB1_pos
    have hterm_int : ∀ m : ℕ,
        ‖lam * Hell lam (((m + N : ℕ) : ℝ) * lam)‖ ≤
          (C₁ * C₂) * ∫ b in (((m + N - 1 : ℕ) : ℝ) * lam)..(((m + N : ℕ) : ℝ) * lam), (1 : ℝ) / b ^ 3 := by
      intro m
      have hmN : 1 ≤ m + N := le_trans hN_pos (Nat.le_add_left N m)
      have ha_pos : 0 < ((m + N - 1 : ℕ) : ℝ) * lam := by
        have hB_le : B - lam ≤ ((m + N - 1 : ℕ) : ℝ) * lam := by
          have hcast : ((m + N - 1 : ℕ) : ℝ) = (m : ℝ) + (N : ℝ) - 1 := by
            rw [Nat.cast_sub hmN, Nat.cast_add, Nat.cast_one]
          rw [hcast]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      have hle_ab : ((m + N - 1 : ℕ) : ℝ) * lam ≤ ((m + N : ℕ) : ℝ) * lam := by
        gcongr; omega
      have hdiff_ab : ((m + N : ℕ) : ℝ) * lam - ((m + N - 1 : ℕ) : ℝ) * lam = lam := by
        have hcast : ((m + N - 1 : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub hmN, Nat.cast_one]
        rw [hcast]; ring
      have hconst_le : lam * (1 / (((m + N : ℕ) : ℝ) * lam) ^ 3) ≤
          ∫ b in (((m + N - 1 : ℕ) : ℝ) * lam)..(((m + N : ℕ) : ℝ) * lam), (1 : ℝ) / b ^ 3 := by
        have hc_int : ContinuousOn (fun b : ℝ => (1 : ℝ) / b ^ 3)
            (uIcc (((m + N - 1 : ℕ) : ℝ) * lam) (((m + N : ℕ) : ℝ) * lam)) := by
          rw [uIcc_of_le hle_ab]
          exact continuousOn_const.div (continuousOn_id.pow 3) fun b hb => pow_ne_zero 3 (lt_of_lt_of_le ha_pos hb.1).ne'
        have hmono := intervalIntegral.integral_mono_on hle_ab (intervalIntegrable_const (μ := volume))
          (hc_int.intervalIntegrable (μ := volume)) fun b hb =>
          one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le ha_pos hb.1) 3)
            (pow_le_pow_left₀ (lt_of_lt_of_le ha_pos hb.1).le hb.2 3)
        rw [intervalIntegral.integral_const, smul_eq_mul, hdiff_ab] at hmono
        exact hmono
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl']
      calc lam * |Hell lam (((m + N : ℕ) : ℝ) * lam)|
          ≤ lam * ((C₁ * C₂) * (1 / (((m + N : ℕ) : ℝ) * lam) ^ 3)) :=
            mul_le_mul_of_nonneg_left (hHell_decay _ (mul_pos (by positivity) hl')) hl'.le
        _ = (C₁ * C₂) * (lam * (1 / (((m + N : ℕ) : ℝ) * lam) ^ 3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hconst_le (by positivity)
    -- Bound partial sums by `C₁ * C₂ * ∫_{b in (N-1)*lam..(M+N)*lam} 1/b^3 ≤ C₁ * C₂ / (2 * (B - 1)^2)`
    have hB1_le : B - 1 ≤ ((N - 1 : ℕ) : ℝ) * lam := by
      have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN_pos, Nat.cast_one]
      rw [this]; nlinarith
    have hsum_eq : ∀ M : ℕ, (∑ m ∈ Finset.range M,
        ∫ b in (((m + N - 1 : ℕ) : ℝ) * lam)..(((m + N : ℕ) : ℝ) * lam), (1 : ℝ) / b ^ 3) =
        ∫ b in (((N - 1 : ℕ) : ℝ) * lam)..(((M + N - 1 : ℕ) : ℝ) * lam), (1 : ℝ) / b ^ 3 := fun M => by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (((N - 1 : ℕ) : ℝ) * lam) ≤ (((M + N - 1 : ℕ) : ℝ) * lam) := by gcongr; omega
        have h2 : (((M + N - 1 : ℕ) : ℝ) * lam) ≤ (((M + N : ℕ) : ℝ) * lam) := by gcongr; omega
        have h3 : M + 1 + N - 1 = M + N := by omega
        rw [h3]
        have hpos0 : 0 < ((N - 1 : ℕ) : ℝ) * lam := lt_of_lt_of_le hB1_pos hB1_le
        have hi_a : IntervalIntegrable (fun b : ℝ => (1 : ℝ) / b ^ 3) volume
            (((N - 1 : ℕ) : ℝ) * lam) (((M + N - 1 : ℕ) : ℝ) * lam) :=
          (continuousOn_const.div (continuousOn_id.pow 3) fun b hb => by
            rw [uIcc_of_le h1] at hb; exact pow_ne_zero 3 (lt_of_lt_of_le hpos0 hb.1).ne').intervalIntegrable
        have hi_b : IntervalIntegrable (fun b : ℝ => (1 : ℝ) / b ^ 3) volume
            (((M + N - 1 : ℕ) : ℝ) * lam) (((M + N : ℕ) : ℝ) * lam) :=
          (continuousOn_const.div (continuousOn_id.pow 3) fun b hb => by
            rw [uIcc_of_le h2] at hb; exact pow_ne_zero 3 (lt_of_lt_of_le (hpos0.trans_le h1) hb.1).ne').intervalIntegrable
        exact intervalIntegral.integral_add_adjacent_intervals hi_a hi_b
    have hpartial : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, ‖lam * Hell lam (((m + N : ℕ) : ℝ) * lam)‖ ≤
          C₁ * C₂ / (2 * (B - 1) ^ 2) := fun M => by
      have hsum_le := Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) => hterm_int m
      rw [← Finset.mul_sum] at hsum_le
      have htele : (∑ m ∈ Finset.range M,
          ∫ b in (((m + N - 1 : ℕ) : ℝ) * lam)..(((m + N : ℕ) : ℝ) * lam), (1 : ℝ) / b ^ 3) ≤
          1 / (2 * (B - 1) ^ 2) := by
        rw [hsum_eq M, intervalIntegral.integral_of_le (by gcongr; omega)]
        calc (∫ b in Ioc (((N - 1 : ℕ) : ℝ) * lam) (((M + N - 1 : ℕ) : ℝ) * lam), (1 : ℝ) / b ^ 3)
            ≤ ∫ b in Ioi (B - 1), (1 : ℝ) / b ^ 3 :=
              setIntegral_mono_set hint_inv.1
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
                    exact (one_div_pos.mpr (pow_pos (lt_trans hB1_pos hb) 3)).le)
                (Eventually.of_forall fun b hb => lt_of_le_of_lt hB1_le hb.1)
          _ = 1 / (2 * (B - 1) ^ 2) := hint_inv.2
      exact hsum_le.trans ((mul_le_mul_of_nonneg_left htele (by positivity)).trans_eq (by ring))
    have hnorm_le := (norm_tsum_le_tsum_norm hsum_tail.norm).trans
      (tsum_le_of_sum_range_le (fun m => norm_nonneg _) hpartial)
    rw [Real.norm_eq_abs] at hnorm_le
    exact hnorm_le.trans_lt htail_small
  -- Piece 2: Continuous tail `< ε / 5`
  have hpiece2 : |∫ b in Ioi ((N : ℝ) * lam), H b| < ε / 5 := by
    have hN_gt : B - 1 < (N : ℝ) * lam := by linarith
    have hN_posR : (0 : ℝ) < (N : ℝ) * lam := by positivity
    obtain ⟨hi, hval⟩ := integrableOn_inv_cube hB1_pos
    have hH_tail : IntegrableOn H (Ioi ((N : ℝ) * lam)) volume :=
      hH_int_Ioi.mono_set fun b hb => lt_trans hN_posR hb
    have hi_mul : IntegrableOn (fun b : ℝ => (C₁ * C₂) * (1 / b ^ 3)) (Ioi (B - 1)) volume :=
      hi.const_mul (C₁ * C₂)
    have hle : |∫ b in Ioi ((N : ℝ) * lam), H b| ≤ (C₁ * C₂) * ∫ b in Ioi (B - 1), (1 : ℝ) / b ^ 3 := by
      have h1 := norm_integral_le_integral_norm (f := H) (μ := volume.restrict (Ioi ((N : ℝ) * lam)))
      rw [Real.norm_eq_abs] at h1
      have h2 : (∫ b in Ioi ((N : ℝ) * lam), ‖H b‖) ≤ ∫ b in Ioi ((N : ℝ) * lam), (C₁ * C₂) * (1 / b ^ 3) := by
        refine setIntegral_mono_on hH_tail.norm (hi_mul.mono_set fun b hb => lt_trans hN_gt hb)
          measurableSet_Ioi fun b hb => ?_
        rw [Real.norm_eq_abs]; exact hH_decay b (lt_trans hN_posR hb)
      have h3 : (∫ b in Ioi ((N : ℝ) * lam), (C₁ * C₂) * (1 / b ^ 3)) ≤
          ∫ b in Ioi (B - 1), (C₁ * C₂) * (1 / b ^ 3) := by
        refine setIntegral_mono_set hi_mul ?_ (Eventually.of_forall fun b hb => lt_trans hN_gt hb)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
        have hb0 : 0 < b := lt_trans hB1_pos hb
        positivity
      have h3' : (∫ b in Ioi (B - 1), (C₁ * C₂) * (1 / b ^ 3)) = (C₁ * C₂) * ∫ b in Ioi (B - 1), (1 : ℝ) / b ^ 3 :=
        integral_const_mul _ _
      rw [h3'] at h3
      exact (h1.trans h2).trans h3
    rw [hval] at hle
    exact (hle.trans_eq (by ring)).trans_lt htail_small
  -- Piece 3: Compact finite sum `Hell` vs `H` `< ε / 5`
  have hpiece3 : |(∑ k ∈ Finset.range N, lam * Hell lam ((k : ℝ) * lam)) -
      (∑ k ∈ Finset.range N, lam * H ((k : ℝ) * lam))| < ε / 5 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, (lam * Hell lam ((k : ℝ) * lam) - lam * H ((k : ℝ) * lam))|
        ≤ ∑ k ∈ Finset.range N, |lam * (Hell lam ((k : ℝ) * lam) - H ((k : ℝ) * lam))| := by
          simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, lam * (Kdiff * lam ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_of_pos hl']
          have hmem : (k : ℝ) * lam ∈ Icc (0 : ℝ) (B + 1) := by
            have hk_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
            exact ⟨by positivity, (mul_le_mul_of_nonneg_right hk_lt.le hl'.le).trans hNlam_le⟩
          exact mul_le_mul_of_nonneg_left (hHell_diff _ hmem) hl'.le
      _ = ((N : ℝ) * lam) * (Kdiff * lam ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (B + 1) * Kdiff * lam ^ 2 := by
          have := mul_le_mul_of_nonneg_right hNlam_le (show 0 ≤ Kdiff * lam ^ 2 by positivity)
          linarith
      _ < ε / 5 := hlam_diff
  -- Piece 4: Compact Riemann sum of continuous `H` on `[0, N * lam]` `< ε / 5`
  have hpiece4 : |(∑ k ∈ Finset.range N, lam * H ((k : ℝ) * lam)) -
      ∫ b in (0 : ℝ)..((N : ℝ) * lam), H b| < ε / 5 := by
    have hint_sum : (∫ b in (0 : ℝ)..((N : ℝ) * lam), H b) =
        ∑ k ∈ Finset.range N, ∫ b in ((k : ℝ) * lam)..(((k + 1 : ℕ) : ℝ) * lam), H b := by
      have hgen : ∀ M : ℕ, (∫ b in (0 : ℝ)..((M : ℝ) * lam), H b) =
          ∑ k ∈ Finset.range M, ∫ b in ((k : ℝ) * lam)..(((k + 1 : ℕ) : ℝ) * lam), H b := fun M => by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ← ih]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hH_cont.intervalIntegrable (μ := volume) 0 ((M : ℝ) * lam))
            (hH_cont.intervalIntegrable (μ := volume) ((M : ℝ) * lam) (((M + 1 : ℕ) : ℝ) * lam))).symm
      exact hgen N
    rw [hint_sum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, (lam * H ((k : ℝ) * lam) -
            ∫ b in ((k : ℝ) * lam)..(((k + 1 : ℕ) : ℝ) * lam), H b)|
        ≤ ∑ k ∈ Finset.range N, |lam * H ((k : ℝ) * lam) -
            ∫ b in ((k : ℝ) * lam)..(((k + 1 : ℕ) : ℝ) * lam), H b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, lam * (ε / (5 * (B + 1))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : ((k + 1 : ℕ) : ℝ) * lam ≤ (N : ℝ) * lam := by
            have : k + 1 ≤ N := Finset.mem_range.mp hk
            gcongr
          have hsub_eq : lam * H ((k : ℝ) * lam) -
              ∫ b in ((k : ℝ) * lam)..(((k + 1 : ℕ) : ℝ) * lam), H b =
              ∫ b in ((k : ℝ) * lam)..(((k + 1 : ℕ) : ℝ) * lam), (H ((k : ℝ) * lam) - H b) := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const (hH_cont.intervalIntegrable _ _),
              intervalIntegral.integral_const, smul_eq_mul]
            have : ((k + 1 : ℕ) : ℝ) * lam - (k : ℝ) * lam = lam := by push_cast; ring
            rw [this]
          rw [hsub_eq]
          have hle_ab : (k : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * lam := by push_cast; linarith
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (5 * (B + 1)))
            (f := fun b => H ((k : ℝ) * lam) - H b)
            (a := (k : ℝ) * lam) (b := ((k + 1 : ℕ) : ℝ) * lam) fun b hb => by
            rw [uIoc_of_le hle_ab] at hb
            have h1 : (k : ℝ) * lam ∈ Icc (0 : ℝ) (B + 1) :=
              ⟨by positivity, hle_ab.trans (hk_le.trans hNlam_le)⟩
            have h2 : b ∈ Icc (0 : ℝ) (B + 1) :=
              ⟨(show (0 : ℝ) ≤ (k : ℝ) * lam by positivity).trans hb.1.le, hb.2.trans (hk_le.trans hNlam_le)⟩
            have hdist : dist ((k : ℝ) * lam) b < δ_uc := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb.1)]
              have : ((k + 1 : ℕ) : ℝ) * lam - (k : ℝ) * lam = lam := by push_cast; ring
              linarith [hb.2]
            have := hδ_uc _ h1 _ h2 hdist
            rw [Real.dist_eq] at this
            rw [Real.norm_eq_abs]; exact this.le
          rw [Real.norm_eq_abs, show ((k + 1 : ℕ) : ℝ) * lam - (k : ℝ) * lam = lam by push_cast; ring,
            abs_of_pos hl'] at hbd
          linarith
      _ = ((N : ℝ) * lam) * (ε / (5 * (B + 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ < (B + 1) * (ε / (5 * (B + 1))) := by
          have hlt : (N : ℝ) * lam < B + 1 := by linarith
          exact mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε / 5 := by field_simp [show (B + 1 : ℝ) ≠ 0 by positivity]
  -- Combine all four pieces
  rw [Real.dist_eq, hcov_eq hl', htsum_split, hint_split]
  set A1 := (∑ k ∈ Finset.range N, lam * Hell lam ((k : ℝ) * lam)) - ∑ k ∈ Finset.range N, lam * H ((k : ℝ) * lam)
  set A2 := (∑ k ∈ Finset.range N, lam * H ((k : ℝ) * lam)) - ∫ b in (0 : ℝ)..((N : ℝ) * lam), H b
  set A3 := ∑' m : ℕ, lam * Hell lam (((m + N : ℕ) : ℝ) * lam)
  set A4 := ∫ b in Ioi ((N : ℝ) * lam), H b
  have hrearr : (∑ k ∈ Finset.range N, lam * Hell lam ((k : ℝ) * lam)) + A3 -
        ((∫ b in (0 : ℝ)..((N : ℝ) * lam), H b) + A4) = A1 + A2 + A3 - A4 := by
    dsimp only [A1, A2, A3, A4]; ring
  rw [hrearr]
  have ht1 := abs_sub (A1 + A2 + A3) A4
  have ht2 := abs_add_le (A1 + A2) A3
  have ht3 := abs_add_le A1 A2
  linarith

end PhysicalAnnulusLimit

/-! ### Section 3: Paired Physical Handle-and-Annulus Return -/

section PairedPhysicalReturn

/-- **Physical Annulus Limit for Arbitrary Compact `C^{24}` Test Functions on `(0, ∞)`.** -/
theorem tendsto_covCoeff_zero (bey : BeyTheorem24)
    (rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl)
    {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : ContDiff ℝ 24 w₁) (hw₂ : ContDiff ℝ 24 w₂)
    (hsupp₁ : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w₁ E = 0) (hsupp₂ : ∀ E : ℝ, E ∉ Icc E₁ E₂ → w₂ E = 0) :
    Tendsto (fun lam : ℝ =>
        if hl : 0 < lam then
          (rh hl).covCoeff 0
            (fun x => w₁ (physicalEnergy (canonicalHeatQ lam) x))
            (fun x => w₂ (physicalEnergy (canonicalHeatQ lam) x))
        else 0)
      (𝓝[>] 0) (𝓝 (physicalAnnulusCoeff w₁ w₂)) := by
  have hE₂ : 0 < E₂ := lt_of_lt_of_le hE₁ hE₁₂
  have hlim := tendsto_fixedEllAnnulusCov_physical hE₁ hE₁₂ (hw₁.of_le (by norm_num)) (hw₂.of_le (by norm_num)) hsupp₁ hsupp₂
  let δ₀ : ℝ := 1 / √(2 * E₂)
  have hδ₀ : 0 < δ₀ := by positivity
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ₀)] with lam hl hlt
  have hl' : 0 < lam := hl
  rw [dif_pos hl']
  have hlam2 : lam ^ 2 * E₂ < 1 / 2 := by
    have h1 : lam ^ 2 < δ₀ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hl', abs_of_pos hδ₀]; exact hlt)
    have h2 : δ₀ ^ 2 = 1 / (2 * E₂) := by dsimp only [δ₀]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [h2] at h1
    have := mul_lt_mul_of_pos_right h1 hE₂
    have hc : 1 / (2 * E₂) * E₂ = 1 / 2 := by field_simp [hE₂.ne']
    linarith
  let a := bohrRawRadius lam
  have ha : 0 < a := div_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl'))))
  let a₀ : ℝ := a * (1 - lam ^ 2 * E₁ / 2)
  have ha₀ : a₀ < a := by
    have hpos : 0 < lam ^ 2 * E₁ / 2 := by positivity
    dsimp only [a₀]; nlinarith
  have hpe_eq : ∀ x : ℝ, physicalEnergy (canonicalHeatQ lam) x = (a - x) / (a * lam ^ 2) := fun x => by
    have hlog : -Real.log (canonicalHeatQ lam) = lam := by unfold canonicalHeatQ; rw [Real.log_exp, neg_neg]
    unfold physicalEnergy bohrRawWallScale a bohrRawRadius; rw [hlog]
  have hcd : ∀ {w : ℝ → ℝ}, ContDiff ℝ 24 w →
      ContDiff ℝ 24 (fun x => w (physicalEnergy (canonicalHeatQ lam) x)) := fun hw => by
    simp_rw [hpe_eq]; exact hw.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hsp : ∀ {w : ℝ → ℝ}, (∀ E, E ∉ Icc E₁ E₂ → w E = 0) →
      ∀ x : ℝ, a₀ ≤ |x| → w (physicalEnergy (canonicalHeatQ lam) x) = 0 := fun hsupp x hx => by
    apply hsupp; rw [hpe_eq]; intro ⟨hlo, hhi⟩
    rcases lt_or_ge x 0 with hxneg | hxpos
    · have hpe_gt : E₂ < (a - x) / (a * lam ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have : a * lam ^ 2 * E₂ < a / 2 := by nlinarith
        linarith
      linarith
    · have hle : a₀ ≤ x := by rwa [abs_of_nonneg hxpos] at hx
      have hpe_lt : (a - x) / (a * lam ^ 2) < E₁ := by
        rw [div_lt_iff₀ (by positivity)]
        have hpos : 0 < a * lam ^ 2 * E₁ := by positivity
        dsimp only [a₀] at hle; nlinarith
      linarith
  exact (rh_covCoeff_zero_eq_fixedEllAnnulusCov_compact_c24 bey (rh hl')
    (hcd hw₁) (hcd hw₂) ha₀ ha₀ (hsp hsupp₁) (hsp hsupp₂)).symm

/-- **Paired Physical Handle-and-Annulus Return (Arbitrary Compact `C^{24}` Test Family on `(0, ∞)`):**
On the identical fixed-`ℓ` native-wall expansion, establishes both
`physicalHandleScale lam * (rh hl).meanCoeff 1 (w i ∘ physicalEnergy q) → physicalHandleCoeff (w i)`
and `(rh hl).covCoeff 0 (w i ∘ physicalEnergy q) (w j ∘ physicalEnergy q) → physicalAnnulusCoeff (w i) (w j)`. -/
theorem paired_physical_handle_and_annulus_return {ι : Type*} (bey : BeyTheorem24)
    (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    (rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl)
    {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE₁₂ : E₁ ≤ E₂)
    (w : ι → ℝ → ℝ) (hw : ∀ i, ContDiff ℝ 24 (w i))
    (hsupp : ∀ i (E : ℝ), E ∉ Icc E₁ E₂ → w i E = 0) :
    (∀ i, Tendsto (fun lam : ℝ =>
        if hl : 0 < lam then
          physicalHandleScale lam *
            (rh hl).meanCoeff 1 (fun x => w i (physicalEnergy (canonicalHeatQ lam) x))
        else 0)
      (𝓝[>] 0) (𝓝 (physicalHandleCoeff (w i)))) ∧
    (∀ i j, Tendsto (fun lam : ℝ =>
        if hl : 0 < lam then
          (rh hl).covCoeff 0
            (fun x => w i (physicalEnergy (canonicalHeatQ lam) x))
            (fun x => w j (physicalEnergy (canonicalHeatQ lam) x))
        else 0)
      (𝓝[>] 0) (𝓝 (physicalAnnulusCoeff (w i) (w j)))) :=
  ⟨fun i => tendsto_physicalHandleScale_mul_meanCoeff_one bey bg rh hE₁ hE₁₂ (hw i) (hsupp i),
   fun i j => tendsto_covCoeff_zero bey rh hE₁ hE₁₂ (hw i) (hw j) (hsupp i) (hsupp j)⟩

/-- **Paired Physical Return Instantiated on the Canonical `N`-Packet Squared-Amplitude Family.** -/
theorem paired_physical_handle_and_annulus_return_canonicalPacket (bey : BeyTheorem24)
    (bg : ∀ {lam : ℝ} (hl : 0 < lam), BGProp11Input lam hl)
    (rh : ∀ {lam : ℝ} (hl : 0 < lam), WeightedRHFixedEllExpansion lam hl)
    {N : ℕ} :
    (∀ i : Fin N, Tendsto (fun lam : ℝ =>
        if hl : 0 < lam then
          physicalHandleScale lam * (rh hl).meanCoeff 1 (nativePacketRawTest lam N i)
        else 0)
      (𝓝[>] 0) (𝓝 (physicalHandleCoeff (fun E => (amplitude i E) ^ 2)))) ∧
    (∀ i j : Fin N, Tendsto (fun lam : ℝ =>
        if hl : 0 < lam then
          (rh hl).covCoeff 0 (nativePacketRawTest lam N i) (nativePacketRawTest lam N j)
        else 0)
      (𝓝[>] 0) (𝓝 (physicalAnnulusCoeff (fun E => (amplitude i E) ^ 2) (fun E => (amplitude j E) ^ 2)))) := by
  have hw : ∀ i : Fin N, ContDiff ℝ 24 (fun E => (amplitude i E) ^ 2) := fun i => by
    unfold amplitude bump scaled
    have hsc : ContDiff ℝ 24 (fun E : ℝ =>
        1 - (2 * ((N : ℝ) * (E - 1) - ((i.val : ℝ) + 1 / 2))) ^ 2) := by fun_prop
    exact (((expNegInvGlue.contDiff (n := 24)).comp hsc).div_const _).pow 2
  have hsupp : ∀ (i : Fin N) (E : ℝ), E ∉ Icc (1 : ℝ) 2 → (amplitude i E) ^ 2 = 0 := fun i E hE => by
    by_contra hne
    have hamp : amplitude i E ≠ 0 := by intro h0; exact hne (by simp [h0])
    have hbump : bump i E ≠ 0 := by intro h0; exact hamp (by simp [amplitude, h0])
    have hpos : 0 < 1 - (scaled i E) ^ 2 :=
      lt_of_not_ge (hbump ∘ expNegInvGlue.zero_of_nonpos)
    have hsc1 : -1 < scaled i E := by nlinarith [sq_nonneg (scaled i E + 1)]
    have hsc2 : scaled i E < 1 := by nlinarith [sq_nonneg (scaled i E - 1)]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    unfold scaled at hsc1 hsc2
    apply hE
    refine ⟨?_, ?_⟩
    · by_contra hlt; push_neg at hlt
      nlinarith [mul_neg_of_pos_of_neg hN (sub_neg.mpr hlt), Nat.cast_nonneg (α := ℝ) i.val]
    · by_contra hgt; push_neg at hgt
      nlinarith [mul_pos hN (sub_pos.mpr hgt)]
  exact paired_physical_handle_and_annulus_return bey bg rh zero_lt_one (by norm_num)
    (fun i E => (amplitude i E) ^ 2) hw hsupp

end PairedPhysicalReturn

end SixBirdsBH.Replica.Gravitational.PacketWard
