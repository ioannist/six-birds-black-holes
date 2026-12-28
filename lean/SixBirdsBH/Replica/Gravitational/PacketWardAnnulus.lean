import SixBirdsBH.Replica.Gravitational.PacketBGCoefficients
import SixBirdsBH.Replica.Gravitational.WallChartWhitening

/-!
# Unclipped Chebyshev Covariance and Full-Polynomial Divided-Difference Contraction

Establishes the fixed-`ℓ` unclipped Chebyshev fluctuation covariance and the full-polynomial
endpoint divided-difference contraction on the native hard-wall gas:
1. Removes mode clipping at fixed degree via the superpolynomial rare-event bound
   `WallRankTail.ranked_tail` and `WallChartWhitening.clippedModeCov_entry_error`, transporting
   ordered-chamber expectations to `nativeWallLaw` via `PacketBGWall.nativeWallLaw_integral_eq_ordered`.
2. Evaluates `nativeWallRealCov lam M p r → ∑_{k≥1} k f̂_k ĝ_k` for all real polynomials `p, r`
   in the Chebyshev cosine-Fourier basis `chebFourierCoeff`.
3. Proves the exact algebraic Chebyshev divided-difference telescoping step for all `m ≥ 1` and
   deduces the full-polynomial endpoint contraction
   `M^2 E[second (chord v)] → (v'(a) + v'(-a) - (v(a) - v(-a)) / a) / 16`
   for every real polynomial `v : Polynomial ℝ`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketWard

open Classical MeasureTheory MeasureTheory.Measure Set Filter Real Polynomial Polynomial.Chebyshev
open scoped ENNReal Topology Interval BigOperators
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.PacketBG
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallChart
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open SixBirdsBH.Replica.Gravitational.BohrBeyEquilibrium
open SixBirdsBH.Replica.Gravitational.BohrBeyRigidity

set_option maxHeartbeats 1200000

/-! ### Section 1: Exact Ordered/Full-Box Covariance Transport & Fixed-Degree Unclipping -/

section UnclippedChebCov

/-- Degree-`k` Chebyshev trace observable `x ↦ T_k(x / a)` on the native band `[-a, a]`. -/
def chebTraceMode (lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (T ℝ (k : ℤ)).eval (x / bohrRawRadius lam)

theorem chebTraceMode_zero (lam : ℝ) (x : ℝ) : chebTraceMode lam 0 x = 1 := by
  simp [chebTraceMode]

theorem chebTraceMode_succ (lam : ℝ) (m : ℕ) (x : ℝ) :
    chebTraceMode lam (m + 1) x = bohrWardTraceMode lam m x := by
  simp [chebTraceMode, bohrWardTraceMode, Nat.cast_add]

theorem chebTraceMode_contDiff (lam : ℝ) (k n : ℕ) :
    ContDiff ℝ n (chebTraceMode lam k) := by
  let P := T ℝ (k : ℤ)
  have hP : ContDiff ℝ n (fun t : ℝ => P.eval t) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) n
  exact hP.comp (contDiff_id.div_const (bohrRawRadius lam))

/-- Real covariance on the ordered chamber `WallInverse.law lam M` for linear statistics. -/
def orderedRealCov (lam : ℝ) (M : ℕ) (f g : ℝ → ℝ) : ℝ :=
  (∫ x, (∑ i : Fin M, f (x i)) * (∑ i : Fin M, g (x i)) ∂WallInverse.law lam M) -
    (∫ x, ∑ i : Fin M, f (x i) ∂WallInverse.law lam M) *
      (∫ x, ∑ i : Fin M, g (x i) ∂WallInverse.law lam M)

/-- Exact equality between full-box `nativeWallRealCov` and ordered-chamber `orderedRealCov`
for any pair of continuous observables `f, g : ℝ → ℝ`. -/
theorem nativeWallRealCov_eq_ordered {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    nativeWallRealCov lam M f g = orderedRealCov lam M f g := by
  have hcf : Continuous (fun x : Fin M → ℝ => ∑ i : Fin M, f (x i)) :=
    continuous_finset_sum _ fun i _ => hf.comp (continuous_apply i)
  have hcg : Continuous (fun x : Fin M → ℝ => ∑ i : Fin M, g (x i)) :=
    continuous_finset_sum _ fun i _ => hg.comp (continuous_apply i)
  have hpf : ∀ (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ),
      (∑ i : Fin M, f (x (σ i))) = ∑ i : Fin M, f (x i) := fun σ x =>
    Fintype.sum_equiv σ (fun i => f (x (σ i))) (fun i => f (x i)) (fun _ => rfl)
  have hpg : ∀ (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ),
      (∑ i : Fin M, g (x (σ i))) = ∑ i : Fin M, g (x i) := fun σ x =>
    Fintype.sum_equiv σ (fun i => g (x (σ i))) (fun i => g (x i)) (fun _ => rfl)
  have h1 := nativeWallLaw_integral_eq_ordered hl hM
    (F := fun x : Fin M → ℝ => (∑ i : Fin M, f (x i)) * (∑ i : Fin M, g (x i)))
    (hcf.mul hcg) (fun σ x => by dsimp only [Function.comp_def]; rw [hpf σ x, hpg σ x])
  have h2 := nativeWallLaw_integral_eq_ordered hl hM hcf hpf
  have h3 := nativeWallLaw_integral_eq_ordered hl hM hcg hpg
  unfold nativeWallRealCov orderedRealCov realLinearStat
  rw [h1, h2, h3]

/-- Centered form of `orderedRealCov` on `WallInverse.law lam M`. -/
theorem orderedRealCov_eq_centered {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 2 ≤ M)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    orderedRealCov lam M f g =
      ∫ X, ((∑ i : Fin M, f (X i)) - ∫ Y, ∑ i : Fin M, f (Y i) ∂WallInverse.law lam M) *
           ((∑ i : Fin M, g (X i)) - ∫ Y, ∑ i : Fin M, g (Y i) ∂WallInverse.law lam M)
        ∂WallInverse.law lam M := by
  haveI := probability hl hM
  let μ := WallInverse.law lam M
  let F : (Fin M → ℝ) → ℝ := fun X => ∑ i : Fin M, f (X i)
  let G : (Fin M → ℝ) → ℝ := fun X => ∑ i : Fin M, g (X i)
  have hFc : Continuous F := continuous_finset_sum _ fun i _ => hf.comp (continuous_apply i)
  have hGc : Continuous G := continuous_finset_sum _ fun i _ => hg.comp (continuous_apply i)
  let μF := ∫ Y, F Y ∂μ
  let μG := ∫ Y, G Y ∂μ
  have hFG : Integrable (fun X => F X * G X) μ := wall_int hl hM (hFc.mul hGc)
  have hFi : Integrable (fun X => μG * F X) μ := (wall_int hl hM hFc).const_mul μG
  have hGi : Integrable (fun X => μF * G X) μ := (wall_int hl hM hGc).const_mul μF
  have h12 : Integrable (fun X => F X * G X - μG * F X) μ := hFG.sub hFi
  have h123 : Integrable (fun X => F X * G X - μG * F X - μF * G X) μ := h12.sub hGi
  have hstep : (∫ X, (F X - μF) * (G X - μG) ∂μ) =
      (∫ X, (F X * G X - μG * F X - μF * G X) + μF * μG ∂μ) :=
    integral_congr_ae (ae_of_all _ fun X => by ring)
  change (∫ X, F X * G X ∂μ) - μF * μG = ∫ X, (F X - μF) * (G X - μG) ∂μ
  rw [hstep, integral_add h123 (integrable_const _), integral_sub h12 hGi,
    integral_sub hFG hFi, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  dsimp only [μF, μG]; ring

/-- Helper: `D^p * Pr(rare hl D) → 0` for any exponent `p : ℕ`. -/
theorem pow_mul_rare_tendsto_zero (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam) (p : ℕ) :
    Tendsto (fun D : ℕ => (D : ℝ) ^ p * (WallInverse.law lam D).real (rare hl D)) atTop (𝓝 0) := by
  obtain ⟨c, hc, htail⟩ := ranked_tail bey hl (fun n => n + 2) (fun n => Nat.le_add_left 2 n)
    (tendsto_add_atTop_nat 2)
  have hdecay : Tendsto (fun D : ℕ => 2 * ((D : ℝ) ^ ((p + 1 : ℕ) : ℝ) * Real.exp (-(D : ℝ) ^ c)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (ward_rank_exponential_tail_tendsto hc (p + 1 : ℕ) tendsto_id).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun D => by positivity) ?_ hdecay
  have hshift : ∀ᶠ D : ℕ in atTop,
      (WallInverse.law lam D).real (rare hl D) ≤ 2 * ((D : ℝ) * Real.exp (-(D : ℝ) ^ c)) := by
    rw [eventually_atTop] at htail ⊢
    obtain ⟨N, hN⟩ := htail
    refine ⟨N + 2, fun D hD => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 2 := ⟨D - 2, by omega⟩
    exact hN d (by omega)
  filter_upwards [hshift] with D hD
  have h1 := mul_le_mul_of_nonneg_left hD (pow_nonneg (Nat.cast_nonneg D) p)
  refine h1.trans_eq ?_
  rw [Real.rpow_natCast, pow_succ]; ring

/-- Fixed-degree unclipping: for fixed `k, m : ℕ`, the unclipped covariance of
`bohrWardTraceMode lam k` and `bohrWardTraceMode lam m` converges to `((k+1)/4) δ_{k,m}`. -/
theorem orderedRealCov_wardTraceMode_tendsto (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    (k m : ℕ) :
    Tendsto (fun D : ℕ => orderedRealCov lam D (bohrWardTraceMode lam k) (bohrWardTraceMode lam m))
      atTop (𝓝 (if k = m then ((k : ℝ) + 1) / 4 else 0)) := by
  obtain ⟨C_cov, hC_cov, hpkg⟩ := clippedModeCov_entry_error bey hl
  let b := WallInverse.wall lam
  have hBnd : ∀ j : ℕ, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ x ∈ Icc (-b) b, |bohrWardTraceMode lam j x| ≤ Bj := fun j => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (trace_smooth j lam).continuous.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB x hx).trans (le_max_right _ _)⟩
  obtain ⟨Bk, hBk, hBk_bd⟩ := hBnd k
  obtain ⟨Bm, hBm, hBm_bd⟩ := hBnd m
  have hmodes_bd : ∀ {j : ℕ} {Bj : ℝ} (_hBj : 0 ≤ Bj)
      (hB : ∀ x ∈ Icc (-b) b, |bohrWardTraceMode lam j x| ≤ Bj)
      {D : ℕ} (hD : 2 ≤ D) {X : Fin D → ℝ} (hX : order lam X),
      |modes lam X j| ≤ 2 * (D : ℝ) * Bj := fun {j Bj} _hBj hB {D} hD {X} hX => by
    haveI := probability hl hD
    have hsum_bd : ∀ Y : Fin D → ℝ, order lam Y →
        |∑ i : Fin D, bohrWardTraceMode lam j (Y i)| ≤ (D : ℝ) * Bj := fun Y hY =>
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => hB (Y i) (abs_le.mp (hY i))).trans_eq (by simp))
    have hint_bd : |∫ Y, ∑ i : Fin D, bohrWardTraceMode lam j (Y i) ∂WallInverse.law lam D| ≤ (D : ℝ) * Bj := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const ((inside lam D).mono fun Y hY => hsum_bd Y hY)).trans_eq
        (by rw [probReal_univ, mul_one])
    unfold modes bohrNativeAnnularModes; dsimp only [id_eq]
    exact (abs_sub _ _).trans (by linarith [hsum_bd X hX, hint_bd])
  have hclip_le_modes : ∀ (j D : ℕ) (X : Fin D → ℝ), |clipped lam j X| ≤ |modes lam X j| := fun j D X => by
    unfold clipped bohrScalarModeClip
    have hth : 0 ≤ threshold lam D j := by
      unfold threshold bohrWardModeClipPrice
      have hnn : 0 ≤ sSup ((fun x => |deriv (bohrWardTraceMode lam j) x|) '' Icc (-b) b) :=
        Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)
      have h1 : (0 : ℝ) ≤ 1 + sSup ((fun x => |deriv (bohrWardTraceMode lam j) x|) '' Icc (-b) b) := by linarith
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)) h1
    rw [abs_le]
    exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (modes lam X j)]) (neg_abs_le _)),
      max_le (by linarith [abs_nonneg (modes lam X j)]) ((min_le_right _ _).trans (le_abs_self _))⟩
  let target := if k = m then ((k : ℝ) + 1) / 4 else 0
  let coeff : ℝ := C_cov * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 5 * wallChebBase lam ^ (k + m)
  let Bkm : ℝ := 24 * Bk * Bm
  have hlim : Tendsto (fun D : ℕ =>
      coeff * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * (WallInverse.law lam D).real (rare hl D)) +
      Bkm * ((D : ℝ) ^ 2 * (WallInverse.law lam D).real (rare hl D))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ => (D : ℝ) ^ (-(5 / 24 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 24)).comp tendsto_natCast_atTop_atTop
    simpa [add_zero, mul_zero] using
      (((h1.add (pow_mul_rare_tendsto_zero bey hl 3)).const_mul coeff).add
        ((pow_mul_rare_tendsto_zero bey hl 2).const_mul Bkm))
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hpkg, hlim ε hε] with D hDpkg hDlim
  obtain ⟨hD2, hnoop, _, hcov_err⟩ := hDpkg
  haveI := probability hl hD2
  let μ := WallInverse.law lam D
  let E := rare hl D
  have hEm : MeasurableSet E := measurable_rare (D := D) hl
  have hcov_eq : orderedRealCov lam D (bohrWardTraceMode lam k) (bohrWardTraceMode lam m) =
      ∫ X, modes lam X k * modes lam X m ∂μ :=
    orderedRealCov_eq_centered hl hD2 (trace_smooth k lam).continuous (trace_smooth m lam).continuous
  have hmean_modes : ∀ j, (∫ X, modes lam X j ∂μ) = 0 := fun j => by
    unfold modes bohrNativeAnnularModes; dsimp only [id_eq]
    have hi : Integrable (fun X : Fin D → ℝ => ∑ i : Fin D, bohrWardTraceMode lam j (X i)) μ :=
      wall_int hl hD2 (continuous_finset_sum _ fun i _ =>
        (trace_smooth j lam).continuous.comp (continuous_apply i))
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, _root_.sub_self]
  have hclip_mean_bd : ∀ {j : ℕ} {Bj : ℝ} (hBj : 0 ≤ Bj)
      (hB : ∀ x ∈ Icc (-b) b, |bohrWardTraceMode lam j x| ≤ Bj),
      |∫ X, clipped lam j X ∂μ| ≤ 4 * (D : ℝ) * Bj * μ.real E := fun {j Bj} hBj hB => by
    have hdiff : (∫ X, clipped lam j X ∂μ) = ∫ X, (clipped lam j X - modes lam X j) ∂μ := by
      rw [integral_sub (wall_int hl hD2 (clip_cont j lam D)) (wall_int hl hD2 (trace_cont j lam D)),
        hmean_modes j, sub_zero]
    rw [hdiff, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_const _).indicator hEm) ?_).trans_eq
      (by rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm])
    filter_upwards [inside lam D] with X hX
    by_cases hXE : X ∈ E
    · rw [Set.indicator_of_mem hXE, Real.norm_eq_abs]
      have h1 := hmodes_bd hBj hB hD2 hX
      exact (abs_sub _ _).trans (by linarith [(hclip_le_modes j D X).trans h1])
    · rw [Set.indicator_of_notMem hXE, hnoop X hX hXE j, _root_.sub_self, norm_zero]
  have hprod_diff : |(∫ X, modes lam X k * modes lam X m ∂μ) -
      (∫ X, clipped lam k X * clipped lam m X ∂μ)| ≤ 8 * (D : ℝ) ^ 2 * Bk * Bm * μ.real E := by
    have hi1 : Integrable (fun X => modes lam X k * modes lam X m) μ :=
      wall_int hl hD2 ((trace_cont k lam D).mul (trace_cont m lam D))
    have hi2 : Integrable (fun X => clipped lam k X * clipped lam m X) μ :=
      wall_int hl hD2 ((clip_cont k lam D).mul (clip_cont m lam D))
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_const _).indicator hEm) ?_).trans_eq
      (by rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm])
    filter_upwards [inside lam D] with X hX
    by_cases hXE : X ∈ E
    · rw [Set.indicator_of_mem hXE, Real.norm_eq_abs]
      have hk1 := hmodes_bd hBk hBk_bd hD2 hX
      have hm1 := hmodes_bd hBm hBm_bd hD2 hX
      have hp1 : |modes lam X k * modes lam X m| ≤ (2 * (D : ℝ) * Bk) * (2 * (D : ℝ) * Bm) := by
        rw [abs_mul]; exact mul_le_mul hk1 hm1 (abs_nonneg _) (by positivity)
      have hp2 : |clipped lam k X * clipped lam m X| ≤ (2 * (D : ℝ) * Bk) * (2 * (D : ℝ) * Bm) := by
        rw [abs_mul]; exact mul_le_mul ((hclip_le_modes k D X).trans hk1)
          ((hclip_le_modes m D X).trans hm1) (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (by nlinarith)
    · rw [Set.indicator_of_notMem hXE, hnoop X hX hXE k, hnoop X hX hXE m, _root_.sub_self, norm_zero]
  have hcent_expand :
      (∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) =
        (∫ X, clipped lam k X * clipped lam m X ∂μ) -
          (∫ X, clipped lam k X ∂μ) * (∫ X, clipped lam m X ∂μ) := by
    let ck := ∫ Y, clipped lam k Y ∂μ
    let cm := ∫ Y, clipped lam m Y ∂μ
    have hik : Integrable (fun X => cm * clipped lam k X) μ := (wall_int hl hD2 (clip_cont k lam D)).const_mul cm
    have him : Integrable (fun X => ck * clipped lam m X) μ := (wall_int hl hD2 (clip_cont m lam D)).const_mul ck
    have hip : Integrable (fun X => clipped lam k X * clipped lam m X) μ :=
      wall_int hl hD2 ((clip_cont k lam D).mul (clip_cont m lam D))
    have h12 : Integrable (fun X => clipped lam k X * clipped lam m X - cm * clipped lam k X) μ := hip.sub hik
    have h123 : Integrable (fun X => (clipped lam k X * clipped lam m X - cm * clipped lam k X) - ck * clipped lam m X) μ :=
      h12.sub him
    have hstep : (∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) =
        ∫ X, ((clipped lam k X * clipped lam m X - cm * clipped lam k X) - ck * clipped lam m X) + ck * cm ∂μ :=
      integral_congr_ae (ae_of_all _ fun X => by unfold centeredClippedMode; dsimp only [ck, cm]; ring)
    rw [hstep, integral_add h123 (integrable_const _),
      integral_sub h12 him, integral_sub hip hik,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [ck, cm]; ring
  have hmean_prod : |(∫ X, clipped lam k X ∂μ) * (∫ X, clipped lam m X ∂μ)| ≤
      16 * (D : ℝ) ^ 2 * Bk * Bm * μ.real E := by
    have hPr1 : μ.real E ≤ 1 := by
      simpa [Measure.real, measure_univ] using ENNReal.toReal_mono (measure_ne_top μ Set.univ)
        (measure_mono (Set.subset_univ E))
    rw [abs_mul]
    calc |∫ X, clipped lam k X ∂μ| * |∫ X, clipped lam m X ∂μ|
        ≤ (4 * (D : ℝ) * Bk * μ.real E) * (4 * (D : ℝ) * Bm * μ.real E) :=
          mul_le_mul (hclip_mean_bd hBk hBk_bd) (hclip_mean_bd hBm hBm_bd) (abs_nonneg _) (by positivity)
      _ = 16 * (D : ℝ) ^ 2 * Bk * Bm * (μ.real E * μ.real E) := by ring
      _ ≤ 16 * (D : ℝ) ^ 2 * Bk * Bm * (μ.real E * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPr1 ENNReal.toReal_nonneg) (by positivity)
      _ = 16 * (D : ℝ) ^ 2 * Bk * Bm * μ.real E := by ring
  have htotal : |orderedRealCov lam D (bohrWardTraceMode lam k) (bohrWardTraceMode lam m) - target| ≤
      coeff * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E) +
      Bkm * ((D : ℝ) ^ 2 * μ.real E) := by
    rw [hcov_eq]
    have hsplit : (∫ X, modes lam X k * modes lam X m ∂μ) - target =
        ((∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) - target) +
        ((∫ X, modes lam X k * modes lam X m ∂μ) - (∫ X, clipped lam k X * clipped lam m X ∂μ)) +
        ((∫ X, clipped lam k X ∂μ) * (∫ X, clipped lam m X ∂μ)) := by
      rw [hcent_expand]; ring
    rw [hsplit]
    have htri : |((∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) - target) +
        ((∫ X, modes lam X k * modes lam X m ∂μ) - (∫ X, clipped lam k X * clipped lam m X ∂μ)) +
        ((∫ X, clipped lam k X ∂μ) * (∫ X, clipped lam m X ∂μ))| ≤
        |(∫ X, centeredClippedMode lam D k X * centeredClippedMode lam D m X ∂μ) - target| +
        |(∫ X, modes lam X k * modes lam X m ∂μ) - (∫ X, clipped lam k X * clipped lam m X ∂μ)| +
        |(∫ X, clipped lam k X ∂μ) * (∫ X, clipped lam m X ∂μ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hbd := add_le_add (add_le_add (hcov_err k m) hprod_diff) hmean_prod
    refine htri.trans (hbd.trans_eq ?_)
    dsimp only [Bkm]; ring
  rw [Real.dist_eq] at hDlim ⊢
  have hRb0 : 0 ≤ wallChebBase lam := zero_le_one.trans (wallChebBase_gt_one hl).le
  have hnn : 0 ≤ coeff * ((D : ℝ) ^ (-(5 / 24 : ℝ)) + (D : ℝ) ^ 3 * μ.real E) +
      Bkm * ((D : ℝ) ^ 2 * μ.real E) := by
    have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
    have hBkm_nn : 0 ≤ Bkm := by dsimp only [Bkm]; positivity
    have hPr_nn : 0 ≤ μ.real E := ENNReal.toReal_nonneg
    positivity
  rw [sub_zero, abs_of_nonneg hnn] at hDlim
  exact htotal.trans_lt hDlim

/-- Unclipped covariance limit for all `chebTraceMode lam j`, `chebTraceMode lam k` (`j, k : ℕ`)
on both `WallInverse.law` and `nativeWallLaw`. -/
theorem nativeWallRealCov_chebTraceMode_tendsto (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    (j k : ℕ) :
    Tendsto (fun M : ℕ => nativeWallRealCov lam M (chebTraceMode lam j) (chebTraceMode lam k))
      atTop (𝓝 (if j = k ∧ 1 ≤ k then (k : ℝ) / 4 else 0)) := by
  have hcongr : ∀ᶠ M : ℕ in atTop,
      nativeWallRealCov lam M (chebTraceMode lam j) (chebTraceMode lam k) =
        orderedRealCov lam M (chebTraceMode lam j) (chebTraceMode lam k) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact nativeWallRealCov_eq_ordered hl hM (chebTraceMode_contDiff lam j 1).continuous
      (chebTraceMode_contDiff lam k 1).continuous
  rw [tendsto_congr' hcongr]
  cases j with
  | zero =>
    have hz : (if (0 : ℕ) = k ∧ 1 ≤ k then (k : ℝ) / 4 else 0) = 0 := by
      split_ifs with h
      · omega
      · rfl
    rw [hz]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    haveI := probability hl hM
    rw [orderedRealCov_eq_centered hl hM (chebTraceMode_contDiff lam 0 1).continuous
      (chebTraceMode_contDiff lam k 1).continuous]
    simp [chebTraceMode_zero]
  | succ j' =>
    cases k with
    | zero =>
      rw [show (if j' + 1 = 0 ∧ 1 ≤ 0 then ((0 : ℕ) : ℝ) / 4 else 0) = 0 by simp]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
      haveI := probability hl hM
      rw [orderedRealCov_eq_centered hl hM (chebTraceMode_contDiff lam (j' + 1) 1).continuous
        (chebTraceMode_contDiff lam 0 1).continuous]
      simp [chebTraceMode_zero]
    | succ k' =>
      have htarget : (if j' + 1 = k' + 1 ∧ 1 ≤ k' + 1 then ((k' + 1 : ℕ) : ℝ) / 4 else 0) =
          (if j' = k' then ((j' : ℝ) + 1) / 4 else 0) := by
        by_cases hjk : j' = k'
        · subst hjk; simp
        · simp [hjk]
      rw [htarget]
      have hfn : (fun M : ℕ => orderedRealCov lam M (chebTraceMode lam (j' + 1)) (chebTraceMode lam (k' + 1))) =
          fun M : ℕ => orderedRealCov lam M (bohrWardTraceMode lam j') (bohrWardTraceMode lam k') := by
        funext M
        rw [show chebTraceMode lam (j' + 1) = bohrWardTraceMode lam j' from funext (chebTraceMode_succ lam j'),
          show chebTraceMode lam (k' + 1) = bohrWardTraceMode lam k' from funext (chebTraceMode_succ lam k')]
      rw [hfn]
      exact orderedRealCov_wardTraceMode_tendsto bey hl j' k'

/-- Connection between `M^2 * E[second (f ⊗ g)]` and `orderedRealCov M f g`:
their difference is `(M * bias M f) * (M * bias M g)`, which vanishes by `WallArcRaw.raw_smooth`. -/
theorem ordered_second_prod_eq {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 2 ≤ M)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (M : ℝ) ^ 2 * (∫ X, WallInverse.second hl X (fun x y => f x * g y) ∂WallInverse.law lam M) =
      orderedRealCov lam M f g + ((M : ℝ) * WallInverse.bias hl M f) * ((M : ℝ) * WallInverse.bias hl M g) := by
  haveI := probability hl hM
  let μ := WallInverse.law lam M
  have hMpos : (0 : ℝ) < M := by positivity
  have hsec_pt : ∀ X : Fin M → ℝ,
      (M : ℝ) ^ 2 * WallInverse.second hl X (fun x y => f x * g y) =
        ((M : ℝ) * delta hl X f) * ((M : ℝ) * delta hl X g) := fun X => by
    have hinner : ∀ x : ℝ, delta hl X (fun y => f x * g y) = f x * delta hl X g := fun x => by
      unfold delta sample; rw [← Finset.mul_sum, integral_const_mul]; ring
    unfold WallInverse.second; simp_rw [hinner]
    have houter : delta hl X (fun x => f x * delta hl X g) = delta hl X f * delta hl X g := by
      unfold delta sample; rw [← Finset.sum_mul, integral_mul_const]; ring
    rw [houter]; ring
  rw [← integral_const_mul]; simp_rw [hsec_pt]
  let A : (Fin M → ℝ) → ℝ := fun X => ∑ i : Fin M, f (X i)
  let B : (Fin M → ℝ) → ℝ := fun X => ∑ i : Fin M, g (X i)
  let cA : ℝ := (M : ℝ) * ∫ x, f x ∂(qLaw hl : Measure ℝ)
  let cB : ℝ := (M : ℝ) * ∫ x, g x ∂(qLaw hl : Measure ℝ)
  have hMd : ∀ X, (M : ℝ) * delta hl X f = A X - cA := fun X => by
    unfold delta sample; dsimp only [A, cA]; rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
  have hMg : ∀ X, (M : ℝ) * delta hl X g = B X - cB := fun X => by
    unfold delta sample; dsimp only [B, cB]; rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
  have hAc : Continuous A := continuous_finset_sum _ fun i _ => hf.comp (continuous_apply i)
  have hBc : Continuous B := continuous_finset_sum _ fun i _ => hg.comp (continuous_apply i)
  have hAi : Integrable A μ := wall_int hl hM hAc
  have hBi : Integrable B μ := wall_int hl hM hBc
  have hAB : Integrable (fun X => A X * B X) μ := wall_int hl hM (hAc.mul hBc)
  have h1 : Integrable (fun X => cB * A X) μ := hAi.const_mul cB
  have h2 : Integrable (fun X => cA * B X) μ := hBi.const_mul cA
  have hbiasA : (M : ℝ) * WallInverse.bias hl M f = (∫ X, A X ∂μ) - cA := by
    rw [WallInverse.bias, ← integral_const_mul]
    simp_rw [hMd]
    rw [integral_sub hAi (integrable_const _), integral_const, probReal_univ, one_smul]
  have hbiasB : (M : ℝ) * WallInverse.bias hl M g = (∫ X, B X ∂μ) - cB := by
    rw [WallInverse.bias, ← integral_const_mul]
    simp_rw [hMg]
    rw [integral_sub hBi (integrable_const _), integral_const, probReal_univ, one_smul]
  have h12 : Integrable (fun X => A X * B X - cB * A X) μ := hAB.sub h1
  have h123 : Integrable (fun X => (A X * B X - cB * A X) - cA * B X) μ := h12.sub h2
  have hstep : (∫ X, ((M : ℝ) * delta hl X f) * ((M : ℝ) * delta hl X g) ∂μ) =
      ∫ X, ((A X * B X - cB * A X) - cA * B X) + cA * cB ∂μ :=
    integral_congr_ae (ae_of_all _ fun X => by dsimp only; rw [hMd, hMg]; ring)
  rw [hstep, integral_add h123 (integrable_const _),
    integral_sub h12 h2, integral_sub hAB h1,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hbiasA, hbiasB]
  unfold orderedRealCov; dsimp only [A, B, μ]; ring

theorem ordered_second_prod_tendsto (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) {L : ℝ}
    (hcov : Tendsto (fun M => nativeWallRealCov lam M f g) atTop (𝓝 L)) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ 2 *
        (∫ X, WallInverse.second hl X (fun x y => f x * g y) ∂WallInverse.law lam M))
      atTop (𝓝 L) := by
  have hord : Tendsto (fun M => orderedRealCov lam M f g) atTop (𝓝 L) :=
    hcov.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun M hM =>
      nativeWallRealCov_eq_ordered hl hM hf.continuous hg.continuous)
  have hprod0 : Tendsto (fun M : ℕ =>
      ((M : ℝ) * WallInverse.bias hl M f) * ((M : ℝ) * WallInverse.bias hl M g)) atTop (𝓝 0) := by
    simpa [mul_zero] using (raw_smooth hl bey hf).mul (raw_smooth hl bey hg)
  have hsum : Tendsto (fun M : ℕ => orderedRealCov lam M f g +
      ((M : ℝ) * WallInverse.bias hl M f) * ((M : ℝ) * WallInverse.bias hl M g)) atTop (𝓝 L) := by
    simpa [add_zero] using hord.add hprod0
  exact hsum.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun M hM =>
    (ordered_second_prod_eq hl hM hf.continuous hg.continuous).symm)

end UnclippedChebCov

/-! ### Section 2: Chebyshev Cosine-Fourier Basis & Polynomial Annulus Covariance -/

section ChebyshevBasis

/-- Chebyshev cosine-Fourier coefficient `(1/π) ∫_0^π f(a cos θ) cos(k θ) dθ`. -/
def chebFourierCoeff (a : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)

theorem chebFourierCoeff_chebT {a : ℝ} (ha : a ≠ 0) (m k : ℕ) :
    chebFourierCoeff a (fun x => (T ℝ (m : ℤ)).eval (x / a)) k =
      if m = k then (if k = 0 then 1 else 1 / 2) else 0 := by
  unfold chebFourierCoeff
  let f₁ : ℝ → ℝ := fun θ => Real.cos (((m + k : ℕ) : ℝ) * θ)
  let f₂ : ℝ → ℝ := fun θ => Real.cos (((Int.natAbs ((m : ℤ) - (k : ℤ)) : ℕ) : ℝ) * θ)
  have heq : (fun θ : ℝ => (T ℝ (m : ℤ)).eval (a * Real.cos θ / a) * Real.cos ((k : ℝ) * θ)) =
      fun θ => (1 / 2 : ℝ) * (f₁ θ + f₂ θ) := by
    funext θ
    have hTcos : (T ℝ (m : ℤ)).eval (Real.cos θ) = Real.cos ((m : ℝ) * θ) := by
      simp [T_real_cos]
    rw [mul_div_cancel_left₀ _ ha, hTcos]
    have hsub : f₂ θ = Real.cos (((m : ℝ) - (k : ℝ)) * θ) := by
      dsimp only [f₂]
      rcases le_total k m with hkm | hmk
      · have h1 : (0 : ℤ) ≤ (m : ℤ) - (k : ℤ) := by omega
        have : (Int.natAbs ((m : ℤ) - (k : ℤ)) : ℝ) = (m : ℝ) - (k : ℝ) := by
          exact_mod_cast Int.natAbs_of_nonneg h1
        rw [this]
      · have h1 : (0 : ℤ) ≤ (k : ℤ) - (m : ℤ) := by omega
        have : (Int.natAbs ((m : ℤ) - (k : ℤ)) : ℝ) = (k : ℝ) - (m : ℝ) := by
          rw [show (m : ℤ) - (k : ℤ) = -((k : ℤ) - (m : ℤ)) by ring, Int.natAbs_neg]
          exact_mod_cast Int.natAbs_of_nonneg h1
        rw [this, show ((k : ℝ) - (m : ℝ)) * θ = -(((m : ℝ) - (k : ℝ)) * θ) by ring, Real.cos_neg]
    rw [hsub]; dsimp only [f₁]
    rw [Nat.cast_add, add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  have hi₁ : IntervalIntegrable f₁ volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable f₂ volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi₁ hi₂]
  dsimp only [f₁, f₂]
  rw [integral_cos_nat_mul_Ioc, integral_cos_nat_mul_Ioc]
  by_cases hmk : m = k
  · subst hmk
    by_cases hk0 : m = 0
    · subst hk0; simp; field_simp [Real.pi_ne_zero]; ring
    · simp [hk0]; field_simp [Real.pi_ne_zero]
  · have hdiff : Int.natAbs ((m : ℤ) - (k : ℤ)) ≠ 0 := by omega
    have hsum : m + k ≠ 0 := by omega
    rw [if_neg hsum, if_neg hdiff, if_neg hmk]; ring

theorem chebFourierCoeff_add (a : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    chebFourierCoeff a (fun x => f x + g x) k =
      chebFourierCoeff a f k + chebFourierCoeff a g k := by
  unfold chebFourierCoeff
  let F₁ : ℝ → ℝ := fun θ => f (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)
  let F₂ : ℝ → ℝ := fun θ => g (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)
  have hi₁ : IntervalIntegrable F₁ volume 0 Real.pi :=
    ((hf.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable F₂ volume 0 Real.pi :=
    ((hg.comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [show (fun θ => (f (a * Real.cos θ) + g (a * Real.cos θ)) * Real.cos ((k : ℝ) * θ)) =
      fun θ => F₁ θ + F₂ θ from funext fun θ => add_mul _ _ _,
    intervalIntegral.integral_add hi₁ hi₂, mul_add]

theorem chebFourierCoeff_const_mul (a c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    chebFourierCoeff a (fun x => c * f x) k = c * chebFourierCoeff a f k := by
  unfold chebFourierCoeff
  rw [show (fun θ => c * f (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ => c * (f (a * Real.cos θ) * Real.cos ((k : ℝ) * θ)) from funext fun θ => mul_assoc _ _ _,
    intervalIntegral.integral_const_mul]; ring

theorem chebFourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (a : ℝ)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) (k : ℕ) :
    chebFourierCoeff a (fun x => ∑ i ∈ s, F i x) k =
      ∑ i ∈ s, chebFourierCoeff a (F i) k := by
  induction s using Finset.induction_on with
  | empty => simp [chebFourierCoeff]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [chebFourierCoeff_add a (hF j (Finset.mem_insert_self j s))
      (continuous_finset_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)) k,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

private theorem chebT_natDegree_leadingCoeff : ∀ n : ℕ,
    (T ℝ (n : ℤ)).natDegree = n ∧ (T ℝ (n : ℤ)).leadingCoeff = if n = 0 then 1 else (2 : ℝ) ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [T_zero]
    | 1 => simp [T_one]
    | k + 2 =>
      have hT := T_add_two ℝ (k : ℤ)
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, hT]
      have ⟨hd1, hl1⟩ := ih (k + 1) (by omega)
      have ⟨hd0, _⟩ := ih k (by omega)
      have h1z : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [h1z]
      have hne1 : T ℝ ((k + 1 : ℕ) : ℤ) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hd1; omega
      have hdegA : (2 * Polynomial.X * T ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 2 := by
        have h2X : (2 * Polynomial.X : Polynomial ℝ) ≠ 0 := by
          intro h0; have := congrArg (fun P => P.coeff 1) h0; simp at this
        have h2Xd : (2 * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
          rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]
          exact Polynomial.natDegree_C_mul_X (2 : ℝ) (by norm_num)
        rw [Polynomial.natDegree_mul h2X hne1, h2Xd, hd1]; omega
      have hlt : (T ℝ (k : ℤ)).natDegree < (2 * Polynomial.X * T ℝ ((k + 1 : ℕ) : ℤ)).natDegree := by omega
      have hdeg : (2 * Polynomial.X * T ℝ ((k + 1 : ℕ) : ℤ) - T ℝ (k : ℤ)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdegA]
      refine ⟨hdeg, ?_⟩
      rw [if_neg (by omega : k + 2 ≠ 0), Polynomial.leadingCoeff_sub_of_degree_lt
        (Polynomial.degree_lt_degree hlt), Polynomial.leadingCoeff_mul]
      have h2Xl : (2 * Polynomial.X : Polynomial ℝ).leadingCoeff = 2 := by
        rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]
        exact Polynomial.leadingCoeff_C_mul_X (2 : ℝ)
      rw [h2Xl, hl1, if_neg (by omega : k + 1 ≠ 0), show k + 2 - 1 = (k + 1 - 1) + 1 by omega, pow_succ']

/-- Chebyshev expansion of any real polynomial `p` on `x ↦ x / a`. -/
theorem exists_poly_cheb_expansion {a : ℝ} (ha : a ≠ 0) (p : Polynomial ℝ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ,
      p.eval x = ∑ k ∈ Finset.range (p.natDegree + 1), c k * (T ℝ (k : ℤ)).eval (x / a) := by
  suffices ∀ (n : ℕ) (q : Polynomial ℝ), q.natDegree ≤ n →
      ∃ c : ℕ → ℝ, ∀ x : ℝ,
        q.eval x = ∑ k ∈ Finset.range (n + 1), c k * (T ℝ (k : ℤ)).eval (x / a) from
    this p.natDegree p le_rfl
  intro n
  induction n with
  | zero =>
    intro q hq
    refine ⟨fun _ => q.coeff 0, fun x => ?_⟩
    rw [Finset.sum_range_one, Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one]
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq)]
    simp
  | succ n ih =>
    intro q hq
    let P : Polynomial ℝ := (T ℝ ((n + 1 : ℕ) : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)
    have hP_eval : ∀ x : ℝ, P.eval x = (T ℝ ((n + 1 : ℕ) : ℤ)).eval (x / a) := fun x => by
      dsimp only [P]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        div_eq_inv_mul]
    have hT_deg : (T ℝ ((n + 1 : ℕ) : ℤ)).natDegree = n + 1 := (chebT_natDegree_leadingCoeff (n + 1)).1
    have hL_deg : (Polynomial.C a⁻¹ * Polynomial.X : Polynomial ℝ).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ (inv_ne_zero ha)
    have hP_deg : P.natDegree = n + 1 := by
      dsimp only [P]; rw [Polynomial.natDegree_comp, hT_deg, hL_deg, mul_one]
    have hP_lc : P.leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_ne_zero]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    let α : ℝ := q.coeff (n + 1) / P.leadingCoeff
    let r : Polynomial ℝ := q - Polynomial.C α * P
    have hr_deg : r.natDegree ≤ n := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (show n + 1 ≤ m by omega) with rfl | hlt
      · have hPc : P.coeff (n + 1) = P.leadingCoeff := by rw [← hP_deg]; rfl
        rw [hPc]; dsimp only [α]; rw [div_mul_cancel₀ _ hP_lc, _root_.sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    obtain ⟨c, hc⟩ := ih r hr_deg
    refine ⟨fun k => if k = n + 1 then α else c k, fun x => ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [if_pos rfl, ← hP_eval x]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        (if k = n + 1 then α else c k) * (T ℝ (k : ℤ)).eval (x / a) = r.eval x := by
      rw [hc x]
      exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.mem_range.mp hk).ne]
    rw [hsum]; simp [r]

/-- Exact identification of the Chebyshev coefficients of any polynomial `p` via `chebFourierCoeff`. -/
theorem poly_eq_cheb_fourier_sum {a : ℝ} (ha : a ≠ 0) (p : Polynomial ℝ) (x : ℝ) :
    p.eval x =
      chebFourierCoeff a (fun t => p.eval t) 0 +
        ∑ k ∈ Finset.Icc 1 p.natDegree,
          2 * chebFourierCoeff a (fun t => p.eval t) k * (T ℝ (k : ℤ)).eval (x / a) := by
  obtain ⟨c, hc⟩ := exists_poly_cheb_expansion ha p
  have hfun : (fun t => p.eval t) =
      fun t => ∑ k ∈ Finset.range (p.natDegree + 1), c k * (T ℝ (k : ℤ)).eval (t / a) := funext hc
  have hcoeff : ∀ m ∈ Finset.range (p.natDegree + 1),
      chebFourierCoeff a (fun t => p.eval t) m = c m * (if m = 0 then 1 else 1 / 2) := fun m hm => by
    rw [hfun, chebFourierCoeff_finset_sum]
    · simp_rw [chebFourierCoeff_const_mul, chebFourierCoeff_chebT ha]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro hnm; exact absurd hm hnm
    · intro k _; exact continuous_const.mul ((Polynomial.continuous _).comp (continuous_id.div_const a))
  rw [hc x]
  have hsplit : Finset.range (p.natDegree + 1) = insert 0 (Finset.Icc 1 p.natDegree) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 := hcoeff 0 (Finset.mem_range.mpr (Nat.succ_pos _))
  simp only [↓reduceIte, mul_one] at h0
  rw [h0, Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_range : k ∈ Finset.range (p.natDegree + 1) := by
    rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hk).2; omega
  have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hck := hcoeff k hk_range
  simp only [hk_ne, ↓reduceIte] at hck
  rw [hck]; ring

/-- Limiting annulus covariance bilinear form on polynomials: `∑_{k ≥ 1} k f̂_k ĝ_k`. -/
def annulusCovPoly (a : ℝ) (p r : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (max p.natDegree r.natDegree),
    (k : ℝ) * chebFourierCoeff a (fun t => p.eval t) k * chebFourierCoeff a (fun t => r.eval t) k

theorem chebFourierCoeff_poly_eq_zero_of_gt {a : ℝ} (ha : a ≠ 0) (p : Polynomial ℝ) {k : ℕ}
    (hk : p.natDegree < k) :
    chebFourierCoeff a (fun t => p.eval t) k = 0 := by
  obtain ⟨c, hc⟩ := exists_poly_cheb_expansion ha p
  rw [show (fun t => p.eval t) = fun t => ∑ m ∈ Finset.range (p.natDegree + 1),
      c m * (T ℝ (m : ℤ)).eval (t / a) from funext hc, chebFourierCoeff_finset_sum]
  · refine Finset.sum_eq_zero fun m hm => ?_
    have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
    rw [chebFourierCoeff_const_mul, chebFourierCoeff_chebT ha, if_neg hmk, mul_zero]
  · intro m _; exact continuous_const.mul ((Polynomial.continuous _).comp (continuous_id.div_const a))

private theorem centered_linear_comb {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 2 ≤ M)
    (Ddeg : ℕ) (c0 : ℝ) (c : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f x = c0 + ∑ k ∈ Finset.Icc 1 Ddeg, c k * chebTraceMode lam k x) (X : Fin M → ℝ) :
    (∑ i : Fin M, f (X i)) - (∫ Y, ∑ i : Fin M, f (Y i) ∂WallInverse.law lam M) =
      ∑ k ∈ Finset.Icc 1 Ddeg, c k *
        ((∑ i : Fin M, chebTraceMode lam k (X i)) -
          ∫ Y, ∑ i : Fin M, chebTraceMode lam k (Y i) ∂WallInverse.law lam M) := by
  haveI := probability hl hM
  have h1 : ∀ Z : Fin M → ℝ, (∑ i : Fin M, f (Z i)) =
      (M : ℝ) * c0 + ∑ k ∈ Finset.Icc 1 Ddeg, c k * ∑ i : Fin M, chebTraceMode lam k (Z i) := fun Z => by
    simp_rw [hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have hi_k : ∀ k ∈ Finset.Icc 1 Ddeg,
      Integrable (fun Y : Fin M → ℝ => c k * ∑ i : Fin M, chebTraceMode lam k (Y i)) (WallInverse.law lam M) :=
    fun k _ => (wall_int hl hM (continuous_finset_sum _ fun i _ =>
      (chebTraceMode_contDiff lam k 1).continuous.comp (continuous_apply i))).const_mul (c k)
  simp_rw [h1]
  rw [integral_add (integrable_const _) (integrable_finset_sum _ hi_k),
    integral_const, probReal_univ, one_smul, integral_finset_sum _ hi_k]
  simp_rw [integral_const_mul, mul_sub, Finset.sum_sub_distrib]; ring

/-- Exact limiting covariance of ANY pair of real polynomials `p, r` on `nativeWallLaw lam M`:
`nativeWallRealCov lam M p r → annulusCovPoly (bohrRawRadius lam) p r`. -/
theorem nativeWallRealCov_poly_tendsto (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    (p r : Polynomial ℝ) :
    Tendsto (fun M : ℕ => nativeWallRealCov lam M (fun x => p.eval x) (fun x => r.eval x))
      atTop (𝓝 (annulusCovPoly (bohrRawRadius lam) p r)) := by
  let a := bohrRawRadius lam
  have ha : a ≠ 0 := (radius_pos hl).ne'
  let Ddeg := max p.natDegree r.natDegree
  let cp (k : ℕ) := 2 * chebFourierCoeff a (fun t => p.eval t) k
  let cr (k : ℕ) := 2 * chebFourierCoeff a (fun t => r.eval t) k
  have hp_exp : ∀ x, p.eval x =
      chebFourierCoeff a (fun t => p.eval t) 0 + ∑ k ∈ Finset.Icc 1 Ddeg, cp k * chebTraceMode lam k x := fun x => by
    rw [poly_eq_cheb_fourier_sum ha p x]; congr 1
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun k hk hnot => ?_
    have hgt : p.natDegree < k := by simp only [Finset.mem_Icc] at hk hnot; omega
    change 2 * chebFourierCoeff a (fun t => p.eval t) k * chebTraceMode lam k x = 0
    rw [chebFourierCoeff_poly_eq_zero_of_gt ha p hgt]; ring
  have hr_exp : ∀ x, r.eval x =
      chebFourierCoeff a (fun t => r.eval t) 0 + ∑ k ∈ Finset.Icc 1 Ddeg, cr k * chebTraceMode lam k x := fun x => by
    rw [poly_eq_cheb_fourier_sum ha r x]; congr 1
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun k hk hnot => ?_
    have hgt : r.natDegree < k := by simp only [Finset.mem_Icc] at hk hnot; omega
    change 2 * chebFourierCoeff a (fun t => r.eval t) k * chebTraceMode lam k x = 0
    rw [chebFourierCoeff_poly_eq_zero_of_gt ha r hgt]; ring
  have hcov_expand : ∀ᶠ M : ℕ in atTop,
      nativeWallRealCov lam M (fun x => p.eval x) (fun x => r.eval x) =
        ∑ j ∈ Finset.Icc 1 Ddeg, ∑ k ∈ Finset.Icc 1 Ddeg,
          cp j * cr k * nativeWallRealCov lam M (chebTraceMode lam j) (chebTraceMode lam k) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    have hMpos : 0 < M := by omega
    rw [nativeWallRealCov_eq_ordered hl hMpos p.continuous r.continuous,
      orderedRealCov_eq_centered hl hM p.continuous r.continuous]
    let Cj (j : ℕ) (X : Fin M → ℝ) : ℝ :=
      (∑ i : Fin M, chebTraceMode lam j (X i)) -
        ∫ Y, ∑ i : Fin M, chebTraceMode lam j (Y i) ∂WallInverse.law lam M
    have hCj_cont : ∀ j, Continuous (Cj j) := fun j =>
      (continuous_finset_sum _ fun i _ =>
        (chebTraceMode_contDiff lam j 1).continuous.comp (continuous_apply i)).sub continuous_const
    have hpt : ∀ X : Fin M → ℝ,
        ((∑ i : Fin M, p.eval (X i)) - ∫ Y, ∑ i : Fin M, p.eval (Y i) ∂WallInverse.law lam M) *
        ((∑ i : Fin M, r.eval (X i)) - ∫ Y, ∑ i : Fin M, r.eval (Y i) ∂WallInverse.law lam M) =
        ∑ j ∈ Finset.Icc 1 Ddeg, ∑ k ∈ Finset.Icc 1 Ddeg, (cp j * cr k) * (Cj j X * Cj k X) := fun X => by
      rw [centered_linear_comb hl hM Ddeg _ cp _ hp_exp X,
        centered_linear_comb hl hM Ddeg _ cr _ hr_exp X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [Cj]; ring
    simp_rw [hpt]
    have hi_jk : ∀ j k, Integrable (fun X => (cp j * cr k) * (Cj j X * Cj k X)) (WallInverse.law lam M) :=
      fun j k => wall_int hl hM (continuous_const.mul ((hCj_cont j).mul (hCj_cont k)))
    rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => hi_jk j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun k _ => hi_jk j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← orderedRealCov_eq_centered hl hM
      (chebTraceMode_contDiff lam j 1).continuous (chebTraceMode_contDiff lam k 1).continuous,
      ← nativeWallRealCov_eq_ordered hl hMpos
      (chebTraceMode_contDiff lam j 1).continuous (chebTraceMode_contDiff lam k 1).continuous]
  rw [tendsto_congr' hcov_expand]
  have hlim : Tendsto (fun M : ℕ =>
      ∑ j ∈ Finset.Icc 1 Ddeg, ∑ k ∈ Finset.Icc 1 Ddeg,
        cp j * cr k * nativeWallRealCov lam M (chebTraceMode lam j) (chebTraceMode lam k))
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 Ddeg, ∑ k ∈ Finset.Icc 1 Ddeg,
        cp j * cr k * (if j = k ∧ 1 ≤ k then (k : ℝ) / 4 else 0))) :=
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
      (nativeWallRealCov_chebTraceMode_tendsto bey hl j k).const_mul (cp j * cr k)
  have heq : (∑ j ∈ Finset.Icc 1 Ddeg, ∑ k ∈ Finset.Icc 1 Ddeg,
      cp j * cr k * (if j = k ∧ 1 ≤ k then (k : ℝ) / 4 else 0)) = annulusCovPoly a p r := by
    unfold annulusCovPoly
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Finset.sum_eq_single j]
    · simp only [hj1, and_self, ↓reduceIte, cp, cr]; ring
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hnj; exact absurd hj hnj
  rwa [heq] at hlim

/-- Weighted-polynomial identification of `rh.covCoeff 0`. -/
theorem rh_covCoeff_zero_eq_annulusCovPoly (bey : BeyTheorem24) {lam : ℝ} {hl : 0 < lam}
    (rh : WeightedRHFixedEllExpansion lam hl) (p r : Polynomial ℝ) :
    let a := bohrRawRadius lam
    let wp : Polynomial ℝ := (Polynomial.C (a ^ 2) - Polynomial.X ^ 2) ^ edgeWeightExponent * p
    let wr : Polynomial ℝ := (Polynomial.C (a ^ 2) - Polynomial.X ^ 2) ^ edgeWeightExponent * r
    rh.covCoeff 0 (weightedEdgePoly a p) (weightedEdgePoly a r) = annulusCovPoly a wp wr := by
  intro a wp wr
  have hwp_eval : (fun x => wp.eval x) = weightedEdgePoly a p := funext fun x => by
    simp [wp, weightedEdgePoly, weightedEdge]
  have hwr_eval : (fun x => wr.eval x) = weightedEdgePoly a r := funext fun x => by
    simp [wr, weightedEdgePoly, weightedEdge]
  have h1 : Tendsto (fun M => nativeWallRealCov lam M (weightedEdgePoly a p) (weightedEdgePoly a r))
      atTop (𝓝 (annulusCovPoly a wp wr)) := by
    rw [← hwp_eval, ← hwr_eval]; exact nativeWallRealCov_poly_tendsto bey hl wp wr
  have h2 : Tendsto (fun M => nativeWallRealCov lam M (weightedEdgePoly a p) (weightedEdgePoly a r))
      atTop (𝓝 (rh.covCoeff 0 (weightedEdgePoly a p) (weightedEdgePoly a r))) := by
    have hrh := rh.hCov_asymp p r
    have hdiff : Tendsto (fun M : ℕ =>
        nativeWallRealCov lam M (weightedEdgePoly a p) (weightedEdgePoly a r) -
          (rh.covCoeff 0 (weightedEdgePoly a p) (weightedEdgePoly a r) +
            (M : ℝ)⁻¹ * rh.covCoeff 1 (weightedEdgePoly a p) (weightedEdgePoly a r)))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds] at hrh ⊢
      intro ε hε
      filter_upwards [hrh ε hε, eventually_ge_atTop (1 : ℕ)] with M hM hM1
      rw [Real.dist_eq, sub_zero] at hM ⊢
      have hMge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      rw [abs_of_nonneg (by positivity)] at hM
      exact (le_mul_of_one_le_left (abs_nonneg _) hMge).trans_lt hM
    have hinv : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * rh.covCoeff 1 (weightedEdgePoly a p) (weightedEdgePoly a r))
        atTop (𝓝 0) := by
      simpa [zero_mul] using tendsto_inv_atTop_nhds_zero_nat.mul_const
        (rh.covCoeff 1 (weightedEdgePoly a p) (weightedEdgePoly a r))
    have hadd := hdiff.add ((tendsto_const_nhds (x := rh.covCoeff 0 (weightedEdgePoly a p) (weightedEdgePoly a r))).add hinv)
    simpa only [zero_add, add_zero, sub_add_cancel] using hadd
  exact tendsto_nhds_unique h2 h1

end ChebyshevBasis

/-! ### Section 3: Full-Polynomial Divided-Difference Contraction (Eq. 1) -/

section PolynomialContraction

/-- Exact endpoint contraction functional `(v'(a) + v'(-a) - (v(a) - v(-a)) / a) / 16`. -/
def endpointContraction (a : ℝ) (v : ℝ → ℝ) : ℝ :=
  (deriv v a + deriv v (-a) - (v a - v (-a)) / a) / 16

private theorem second_add {lam : ℝ} (hl : 0 < lam) {M : ℕ} (X : Fin M → ℝ)
    {F₁ F₂ : ℝ → ℝ → ℝ} (h1 : Continuous (Function.uncurry F₁)) (h2 : Continuous (Function.uncurry F₂)) :
    WallInverse.second hl X (fun x y => F₁ x y + F₂ x y) =
      WallInverse.second hl X F₁ + WallInverse.second hl X F₂ := by
  have hlin : ∀ x, delta hl X (fun y => F₁ x y + F₂ x y) = delta hl X (F₁ x) + delta hl X (F₂ x) := fun x => by
    unfold delta sample
    have hi1 : Integrable (F₁ x) (qLaw hl : Measure ℝ) :=
      (on_q hl).int (h1.comp (continuous_const.prodMk continuous_id))
    have hi2 : Integrable (F₂ x) (qLaw hl : Measure ℝ) :=
      (on_q hl).int (h2.comp (continuous_const.prodMk continuous_id))
    rw [Finset.sum_add_distrib, mul_add, integral_add hi1 hi2]; ring
  unfold WallInverse.second
  simp_rw [hlin]
  have hd1 : Integrable (fun x => delta hl X (F₁ x)) (qLaw hl : Measure ℝ) := (on_q hl).int (delta_cont hl X h1)
  have hd2 : Integrable (fun x => delta hl X (F₂ x)) (qLaw hl : Measure ℝ) := (on_q hl).int (delta_cont hl X h2)
  change (M : ℝ)⁻¹ * (∑ i : Fin M, (delta hl X (F₁ (X i)) + delta hl X (F₂ (X i)))) -
      (∫ x, (delta hl X (F₁ x) + delta hl X (F₂ x)) ∂(qLaw hl : Measure ℝ)) =
      ((M : ℝ)⁻¹ * (∑ i : Fin M, delta hl X (F₁ (X i))) - ∫ x, delta hl X (F₁ x) ∂(qLaw hl : Measure ℝ)) +
      ((M : ℝ)⁻¹ * (∑ i : Fin M, delta hl X (F₂ (X i))) - ∫ x, delta hl X (F₂ x) ∂(qLaw hl : Measure ℝ))
  rw [Finset.sum_add_distrib, mul_add, integral_add hd1 hd2]
  ring

private theorem second_smul {lam : ℝ} (hl : 0 < lam) {M : ℕ} (X : Fin M → ℝ) (c : ℝ)
    (F : ℝ → ℝ → ℝ) :
    WallInverse.second hl X (fun x y => c * F x y) = c * WallInverse.second hl X F := by
  have h1 : ∀ x, delta hl X (fun y => c * F x y) = c * delta hl X (F x) := fun x => by
    unfold delta sample; rw [← Finset.mul_sum, integral_const_mul]; ring
  unfold WallInverse.second; simp_rw [h1]
  unfold delta sample; rw [← Finset.mul_sum, integral_const_mul]; ring

private theorem second_finset_sum {ι : Type*} (s : Finset ι) {lam : ℝ} (hl : 0 < lam)
    {M : ℕ} (hM : 0 < M) (X : Fin M → ℝ) (F : ι → ℝ → ℝ → ℝ)
    (hF : ∀ j ∈ s, Continuous (Function.uncurry (F j))) :
    WallInverse.second hl X (fun x y => ∑ j ∈ s, F j x y) =
      ∑ j ∈ s, WallInverse.second hl X (F j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change delta hl X (fun _ => delta hl X (fun _ => 0)) = 0
    simp_rw [delta_const hl hM]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hFs : Continuous (Function.uncurry fun x y => ∑ i ∈ s, F i x y) :=
      continuous_finset_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [second_add hl X (hF j (Finset.mem_insert_self j s)) hFs,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

private theorem sum_Ico_telescope {m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 1 m, (g (j + 1) - g j) = g m - g 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hm with h0 | hlt
    · have hk0 : k = 0 := by omega
      subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      rw [Finset.sum_Ico_succ_top hk1, ih hk1]; ring

/-- Exact algebraic Chebyshev divided-difference telescoping step for every `m ≥ 1`. -/
theorem chord_chebTraceMode_step {lam : ℝ} (hl : 0 < lam) {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    let a := bohrRawRadius lam
    WallInverse.chord (chebTraceMode lam (m + 1)) x y -
      WallInverse.chord (chebTraceMode lam (m - 1)) x y =
      (2 / a) * chebTraceMode lam m x + (2 / a) * chebTraceMode lam m y +
        (4 / a) * ∑ j ∈ Finset.Ico 1 m, chebTraceMode lam j x * chebTraceMode lam (m - j) y := by
  intro a
  have ha : a ≠ 0 := (radius_pos hl).ne'
  let LHS : ℝ → ℝ := fun z =>
    WallInverse.chord (chebTraceMode lam (m + 1)) x z - WallInverse.chord (chebTraceMode lam (m - 1)) x z
  let RHS : ℝ → ℝ := fun z =>
    (2 / a) * chebTraceMode lam m x + (2 / a) * chebTraceMode lam m z +
      (4 / a) * ∑ j ∈ Finset.Ico 1 m, chebTraceMode lam j x * chebTraceMode lam (m - j) z
  have hLHS_cont : Continuous LHS :=
    ((chord_cont (chebTraceMode_contDiff lam (m + 1) 1)).comp (continuous_const.prodMk continuous_id)).sub
      ((chord_cont (chebTraceMode_contDiff lam (m - 1) 1)).comp (continuous_const.prodMk continuous_id))
  have hRHS_cont : Continuous RHS :=
    (continuous_const.add (continuous_const.mul (chebTraceMode_contDiff lam m 1).continuous)).add
      (continuous_const.mul (continuous_finset_sum _ fun j _ =>
        continuous_const.mul (chebTraceMode_contDiff lam (m - j) 1).continuous))
  change LHS y = RHS y
  refine WallInverse.extend (f := LHS) (g := RHS) x hLHS_cont hRHS_cont ?_ y
  intro z hzx
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hzx))
  dsimp only [LHS, RHS]
  rw [mul_sub, chord_mul (chebTraceMode_contDiff lam (m + 1) 1),
    chord_mul (chebTraceMode_contDiff lam (m - 1) 1)]
  have hrec : ∀ (k : ℕ) (_hk : 1 ≤ k) (t : ℝ),
      2 * (t / a) * chebTraceMode lam k t = chebTraceMode lam (k + 1) t + chebTraceMode lam (k - 1) t :=
    fun k hk t => by
      unfold chebTraceMode
      have hT := T_add_two ℝ ((k - 1 : ℕ) : ℤ)
      rw [show ((k - 1 : ℕ) : ℤ) + 2 = ((k + 1 : ℕ) : ℤ) by omega,
        show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega] at hT
      have hev := congrArg (fun P => P.eval (t / a)) hT
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hev
      linarith
  have hS1 : ∑ j ∈ Finset.Ico 1 m,
      (chebTraceMode lam (j + 1) x * chebTraceMode lam (m - j) z -
        chebTraceMode lam j x * chebTraceMode lam (m - j + 1) z) =
      chebTraceMode lam m x * chebTraceMode lam 1 z - chebTraceMode lam 1 x * chebTraceMode lam m z := by
    let g : ℕ → ℝ := fun j => chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) z
    have hcongr : ∑ j ∈ Finset.Ico 1 m,
        (chebTraceMode lam (j + 1) x * chebTraceMode lam (m - j) z -
          chebTraceMode lam j x * chebTraceMode lam (m - j + 1) z) =
        ∑ j ∈ Finset.Ico 1 m, (g (j + 1) - g j) :=
      Finset.sum_congr rfl fun j hj => by
        have ⟨_, h2⟩ := Finset.mem_Ico.mp hj
        dsimp only [g]
        rw [show m + 1 - (j + 1) = m - j by omega, show m + 1 - j = m - j + 1 by omega]
    rw [hcongr, sum_Ico_telescope hm g]
    dsimp only [g]; rw [show m + 1 - m = 1 by omega, show m + 1 - 1 = m by omega]
  have hS2 : ∑ j ∈ Finset.Ico 1 m,
      (chebTraceMode lam (j - 1) x * chebTraceMode lam (m - j) z -
        chebTraceMode lam j x * chebTraceMode lam (m - j - 1) z) =
      chebTraceMode lam 0 x * chebTraceMode lam (m - 1) z - chebTraceMode lam (m - 1) x * chebTraceMode lam 0 z := by
    let g : ℕ → ℝ := fun j => chebTraceMode lam (j - 1) x * chebTraceMode lam (m - j) z
    have hcongr : ∑ j ∈ Finset.Ico 1 m,
        (chebTraceMode lam (j - 1) x * chebTraceMode lam (m - j) z -
          chebTraceMode lam j x * chebTraceMode lam (m - j - 1) z) =
        -(∑ j ∈ Finset.Ico 1 m, (g (j + 1) - g j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => by
        have ⟨_, h2⟩ := Finset.mem_Ico.mp hj
        dsimp only [g]
        rw [show j + 1 - 1 = j by omega, show m - (j + 1) = m - j - 1 by omega]; ring
    rw [hcongr, sum_Ico_telescope hm g]
    dsimp only [g]; rw [show m - m = 0 by omega, show (1 : ℕ) - 1 = 0 by omega]; ring
  have hinner : (x - z) * ((4 / a) * ∑ j ∈ Finset.Ico 1 m, chebTraceMode lam j x * chebTraceMode lam (m - j) z) =
      2 * (chebTraceMode lam m x * chebTraceMode lam 1 z - chebTraceMode lam 1 x * chebTraceMode lam m z) +
      2 * (chebTraceMode lam (m - 1) z - chebTraceMode lam (m - 1) x) := by
    have hmul : (x - z) * ((4 / a) * ∑ j ∈ Finset.Ico 1 m, chebTraceMode lam j x * chebTraceMode lam (m - j) z) =
        2 * ∑ j ∈ Finset.Ico 1 m,
          ((2 * (x / a) * chebTraceMode lam j x) * chebTraceMode lam (m - j) z -
            chebTraceMode lam j x * (2 * (z / a) * chebTraceMode lam (m - j) z)) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp [ha]; ring
    rw [hmul]
    have hterm : ∑ j ∈ Finset.Ico 1 m,
        ((2 * (x / a) * chebTraceMode lam j x) * chebTraceMode lam (m - j) z -
          chebTraceMode lam j x * (2 * (z / a) * chebTraceMode lam (m - j) z)) =
        (∑ j ∈ Finset.Ico 1 m,
          (chebTraceMode lam (j + 1) x * chebTraceMode lam (m - j) z -
            chebTraceMode lam j x * chebTraceMode lam (m - j + 1) z)) +
        (∑ j ∈ Finset.Ico 1 m,
          (chebTraceMode lam (j - 1) x * chebTraceMode lam (m - j) z -
            chebTraceMode lam j x * chebTraceMode lam (m - j - 1) z)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
      rw [hrec j hj1 x, hrec (m - j) (by omega) z]; ring
    rw [hterm, hS1, hS2, chebTraceMode_zero, chebTraceMode_zero]; ring
  have hT1 : ∀ t, chebTraceMode lam 1 t = t / a := fun t => by simp [chebTraceMode, T_one, a]
  have houter : (x - z) * ((2 / a) * chebTraceMode lam m x + (2 / a) * chebTraceMode lam m z) =
      (chebTraceMode lam (m + 1) x + chebTraceMode lam (m - 1) x) -
      (chebTraceMode lam (m + 1) z + chebTraceMode lam (m - 1) z) -
      2 * (chebTraceMode lam m x * chebTraceMode lam 1 z - chebTraceMode lam 1 x * chebTraceMode lam m z) := by
    rw [hT1 x, hT1 z, ← hrec m hm x, ← hrec m hm z]
    field_simp [ha]; ring
  rw [mul_add, houter, hinner]; ring

private theorem chebT_eval_endpoints : ∀ n : ℕ,
    (T ℝ (n : ℤ)).eval 1 = 1 ∧ (T ℝ (n : ℤ)).eval (-1) = (-1 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [T_zero]
    | 1 => simp [T_one]
    | k + 2 =>
      have hT := T_add_two ℝ (k : ℤ)
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, hT]
      have ⟨h1a, h1b⟩ := ih (k + 1) (by omega)
      have ⟨h0a, h0b⟩ := ih k (by omega)
      constructor
      · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, h1a, h0a]; ring
      · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, h1b, h0b, pow_succ, pow_succ]; ring

private theorem chebU_eval_endpoints : ∀ n : ℕ,
    (U ℝ (n : ℤ)).eval 1 = (n : ℝ) + 1 ∧ (U ℝ (n : ℤ)).eval (-1) = (-1 : ℝ) ^ n * ((n : ℝ) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [U_zero]
    | 1 => simp [U_one]; norm_num
    | k + 2 =>
      have hU := U_add_two ℝ (k : ℤ)
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, hU]
      have ⟨h1a, h1b⟩ := ih (k + 1) (by omega)
      have ⟨h0a, h0b⟩ := ih k (by omega)
      constructor
      · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, h1a, h0a]; push_cast; ring
      · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, h1b, h0b, pow_succ, pow_succ]
        push_cast; ring

/-- Endpoint contraction value on `chebTraceMode lam n`: `0` for even `n`, `m(m+1)/(2a)` for `n = 2m+1`. -/
theorem endpointContraction_chebTraceMode {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    endpointContraction (bohrRawRadius lam) (chebTraceMode lam n) =
      if n % 2 = 0 then 0 else (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) + 1)) / (2 * bohrRawRadius lam) := by
  let a := bohrRawRadius lam
  have ha : a ≠ 0 := (radius_pos hl).ne'
  have ⟨hT1, hTneg⟩ := chebT_eval_endpoints n
  have hval_pos : chebTraceMode lam n a = 1 := by simp [chebTraceMode, a, div_self ha, hT1]
  have hval_neg : chebTraceMode lam n (-a) = (-1 : ℝ) ^ n := by
    unfold chebTraceMode; rw [neg_div, show a / bohrRawRadius lam = 1 from div_self ha]; exact hTneg
  have hderiv : ∀ x : ℝ, deriv (chebTraceMode lam n) x =
      a⁻¹ * ((T ℝ (n : ℤ)).derivative).eval (x / a) := fun x => by
    have hd : HasDerivAt (chebTraceMode lam n)
        (((T ℝ (n : ℤ)).derivative).eval (x / a) * (1 / a)) x := by
      unfold chebTraceMode
      simpa only [Function.comp_def, id_eq] using
        (((T ℝ (n : ℤ)).hasDerivAt (x / a)).comp x ((hasDerivAt_id x).div_const a))
    rw [hd.deriv]; ring
  have hTd : ((T ℝ (n : ℤ)).derivative).eval 1 = (n : ℝ) ^ 2 ∧
      ((T ℝ (n : ℤ)).derivative).eval (-1) = (-1 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2 := by
    cases n with
    | zero => simp
    | succ k =>
      have hTU := T_derivative_eq_U (R := ℝ) ((k + 1 : ℕ) : ℤ)
      rw [hTU, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
      have ⟨hU1, hUn⟩ := chebU_eval_endpoints k
      constructor
      · simp only [Polynomial.eval_mul, Polynomial.eval_intCast, hU1]; push_cast; ring
      · simp only [Polynomial.eval_mul, Polynomial.eval_intCast, hUn, pow_succ]; push_cast; ring
  unfold endpointContraction
  rw [hderiv a, hderiv (-a), div_self ha, show -a / a = -1 by field_simp [ha],
    hTd.1, hTd.2, hval_pos, hval_neg]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos (by omega : (m + m) % 2 = 0)]
    have hp1 : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (m + m + 1) = -1 := by rw [pow_succ, hp1]; norm_num
    rw [hp2, hp1]; ring
  · rw [if_neg (by omega : (2 * m + 1) % 2 ≠ 0), show (2 * m + 1) / 2 = m by omega]
    have hp1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, hp1]; norm_num
    rw [hp2, hp1]; dsimp only [a]; push_cast; field_simp [ha]; ring

/-- **Basis Contraction Limit:** `M^2 E[second (chord (chebTraceMode lam n))] → endpointContraction a (chebTraceMode lam n)`
for EVERY `n : ℕ`, proved by 2-step induction from `chord_chebTraceMode_step`. -/
theorem ordered_second_chord_chebTraceMode_tendsto (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam) :
    ∀ n : ℕ,
      Tendsto (fun M : ℕ => (M : ℝ) ^ 2 *
          ∫ X, WallInverse.second hl X (WallInverse.chord (chebTraceMode lam n)) ∂WallInverse.law lam M)
        atTop (𝓝 (endpointContraction (bohrRawRadius lam) (chebTraceMode lam n))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let a := bohrRawRadius lam
    have ha : a ≠ 0 := (radius_pos hl).ne'
    match n with
    | 0 =>
      rw [endpointContraction_chebTraceMode hl 0, if_pos (by decide)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
      have hch : ∀ x y, WallInverse.chord (chebTraceMode lam 0) x y = 0 := fun x y => by
        unfold WallInverse.chord
        have hd : ∀ t, deriv (chebTraceMode lam 0) t = 0 := fun t => by
          rw [show chebTraceMode lam 0 = fun _ => 1 from funext (chebTraceMode_zero lam)]; exact deriv_const t 1
        simp [hd]
      have hMpos : 0 < M := by omega
      have hsec : ∀ X : Fin M → ℝ, WallInverse.second hl X (WallInverse.chord (chebTraceMode lam 0)) = 0 := fun X => by
        change delta hl X (fun x => delta hl X (fun y => WallInverse.chord (chebTraceMode lam 0) x y)) = 0
        simp_rw [hch, delta_const hl hMpos]
      simp_rw [hsec]; rw [integral_zero, mul_zero]
    | 1 =>
      rw [endpointContraction_chebTraceMode hl 1, if_neg (by decide)]
      simp only [Nat.reduceDiv, Nat.cast_zero, zero_mul, zero_div]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
      have hMpos : 0 < M := by omega
      have hch : ∀ x y, WallInverse.chord (chebTraceMode lam 1) x y = a⁻¹ := fun x y => by
        unfold WallInverse.chord
        have h1 : chebTraceMode lam 1 = fun t => t / a := funext fun t => by simp [chebTraceMode, T_one, a]
        have hd : ∀ t, deriv (chebTraceMode lam 1) t = a⁻¹ := fun t => by
          rw [h1]; exact ((hasDerivAt_id t).div_const a).deriv.trans (one_div a)
        simp [hd]
      have hsec : ∀ X : Fin M → ℝ, WallInverse.second hl X (WallInverse.chord (chebTraceMode lam 1)) = 0 := fun X => by
        change delta hl X (fun x => delta hl X (fun y => WallInverse.chord (chebTraceMode lam 1) x y)) = 0
        simp_rw [hch, delta_const hl hMpos]
      simp_rw [hsec]; rw [integral_zero, mul_zero]
    | m + 2 =>
      have hprev := ih m (by omega)
      have hstep_eq : ∀ᶠ M : ℕ in atTop,
          (M : ℝ) ^ 2 * (∫ X, WallInverse.second hl X (WallInverse.chord (chebTraceMode lam (m + 2))) ∂WallInverse.law lam M) =
            (M : ℝ) ^ 2 * (∫ X, WallInverse.second hl X (WallInverse.chord (chebTraceMode lam m)) ∂WallInverse.law lam M) +
            (4 / a) * ∑ j ∈ Finset.Ico 1 (m + 1),
              (M : ℝ) ^ 2 * (∫ X, WallInverse.second hl X
                (fun x y => chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) ∂WallInverse.law lam M) := by
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
        have hMpos : 0 < M := by omega
        have hc_j : ∀ j ∈ Finset.Ico 1 (m + 1),
            Continuous (Function.uncurry fun x y => chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) :=
          fun j _ => ((chebTraceMode_contDiff lam j 1).continuous.comp continuous_fst).mul
            ((chebTraceMode_contDiff lam (m + 1 - j) 1).continuous.comp continuous_snd)
        have hpt : ∀ X : Fin M → ℝ,
            WallInverse.second hl X (WallInverse.chord (chebTraceMode lam (m + 2))) =
              WallInverse.second hl X (WallInverse.chord (chebTraceMode lam m)) +
              (4 / a) * ∑ j ∈ Finset.Ico 1 (m + 1),
                WallInverse.second hl X (fun x y => chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) := fun X => by
          have hch_eq : WallInverse.chord (chebTraceMode lam (m + 2)) =
              fun x y => WallInverse.chord (chebTraceMode lam m) x y +
                (((2 / a) * chebTraceMode lam (m + 1) x + (2 / a) * chebTraceMode lam (m + 1) y) +
                (4 / a) * ∑ j ∈ Finset.Ico 1 (m + 1), chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) := by
            funext x y
            have hs := chord_chebTraceMode_step hl (m := m + 1) (by omega) x y
            dsimp only at hs; rw [show m + 1 - 1 = m by omega] at hs; linarith
          have hc_rx : Continuous (Function.uncurry fun (x _ : ℝ) => (2 / a) * chebTraceMode lam (m + 1) x) :=
            continuous_const.mul ((chebTraceMode_contDiff lam (m + 1) 1).continuous.comp continuous_fst)
          have hc_ry : Continuous (Function.uncurry fun (_ y : ℝ) => (2 / a) * chebTraceMode lam (m + 1) y) :=
            continuous_const.mul ((chebTraceMode_contDiff lam (m + 1) 1).continuous.comp continuous_snd)
          have hc_sum : Continuous (Function.uncurry fun x y =>
              ∑ j ∈ Finset.Ico 1 (m + 1), chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) :=
            continuous_finset_sum _ hc_j
          have hc_scaled : Continuous (Function.uncurry fun x y =>
              (4 / a) * ∑ j ∈ Finset.Ico 1 (m + 1), chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) :=
            continuous_const.mul hc_sum
          have hc_rxy : Continuous (Function.uncurry fun x y =>
              (2 / a) * chebTraceMode lam (m + 1) x + (2 / a) * chebTraceMode lam (m + 1) y) := hc_rx.add hc_ry
          have hc_tail : Continuous (Function.uncurry fun x y =>
              ((2 / a) * chebTraceMode lam (m + 1) x + (2 / a) * chebTraceMode lam (m + 1) y) +
              (4 / a) * ∑ j ∈ Finset.Ico 1 (m + 1), chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) :=
            hc_rxy.add hc_scaled
          have hrx0 : WallInverse.second hl X (fun x _ => (2 / a) * chebTraceMode lam (m + 1) x) = 0 := by
            change delta hl X (fun x => delta hl X (fun _ => (2 / a) * chebTraceMode lam (m + 1) x)) = 0
            simp_rw [delta_const hl hMpos]
          have hry0 : WallInverse.second hl X (fun _ y => (2 / a) * chebTraceMode lam (m + 1) y) = 0 := by
            unfold WallInverse.second; exact delta_const hl hMpos X _
          rw [hch_eq, second_add hl X (chord_cont (chebTraceMode_contDiff lam m 1)) hc_tail,
            second_add hl X hc_rxy hc_scaled,
            second_add hl X hc_rx hc_ry, hrx0, hry0, add_zero, zero_add,
            second_smul hl X (4 / a), second_finset_sum _ hl hMpos X _ hc_j]
        simp_rw [hpt]
        have hi_m : Integrable (fun X => WallInverse.second hl X (WallInverse.chord (chebTraceMode lam m)))
            (WallInverse.law lam M) := wall_int hl hM (second_cont hl M (chebTraceMode_contDiff lam m 1))
        have hi_j : ∀ j ∈ Finset.Ico 1 (m + 1),
            Integrable (fun X => WallInverse.second hl X
              (fun x y => chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y)) (WallInverse.law lam M) :=
          fun j _ => wall_int hl hM (by
            have hpt_j : (fun X : Fin M → ℝ => WallInverse.second hl X
                (fun x y => chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y)) =
                fun X => delta hl X (chebTraceMode lam j) * delta hl X (chebTraceMode lam (m + 1 - j)) := by
              funext X
              have hinner : ∀ x : ℝ, delta hl X (fun y => chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) =
                  chebTraceMode lam j x * delta hl X (chebTraceMode lam (m + 1 - j)) := fun x => by
                unfold delta sample; rw [← Finset.mul_sum, integral_const_mul]; ring
              unfold WallInverse.second; simp_rw [hinner]
              unfold delta sample; rw [← Finset.sum_mul, integral_mul_const]; ring
            rw [hpt_j]
            exact (error_cont hl M (chebTraceMode_contDiff lam j 1).continuous).mul
              (error_cont hl M (chebTraceMode_contDiff lam (m + 1 - j) 1).continuous))
        rw [integral_add hi_m ((integrable_finset_sum _ hi_j).const_mul (4 / a)),
          integral_const_mul, integral_finset_sum _ hi_j, mul_add, ← mul_assoc,
          mul_comm ((M : ℝ) ^ 2) (4 / a), mul_assoc, Finset.mul_sum]
      rw [tendsto_congr' hstep_eq]
      have hsum_lim : Tendsto (fun M : ℕ =>
          (4 / a) * ∑ j ∈ Finset.Ico 1 (m + 1),
            (M : ℝ) ^ 2 * (∫ X, WallInverse.second hl X
              (fun x y => chebTraceMode lam j x * chebTraceMode lam (m + 1 - j) y) ∂WallInverse.law lam M))
          atTop (𝓝 ((4 / a) * ∑ j ∈ Finset.Ico 1 (m + 1),
            if j = m + 1 - j ∧ 1 ≤ m + 1 - j then ((m + 1 - j : ℕ) : ℝ) / 4 else 0)) :=
        (tendsto_finset_sum _ fun j _ => ordered_second_prod_tendsto bey hl
          (chebTraceMode_contDiff lam j 4) (chebTraceMode_contDiff lam (m + 1 - j) 4)
          (nativeWallRealCov_chebTraceMode_tendsto bey hl j (m + 1 - j))).const_mul (4 / a)
      have hcomb := hprev.add hsum_lim
      have heq : endpointContraction a (chebTraceMode lam m) +
          (4 / a) * ∑ j ∈ Finset.Ico 1 (m + 1),
            (if j = m + 1 - j ∧ 1 ≤ m + 1 - j then ((m + 1 - j : ℕ) : ℝ) / 4 else 0) =
          endpointContraction a (chebTraceMode lam (m + 2)) := by
        rw [endpointContraction_chebTraceMode hl m, endpointContraction_chebTraceMode hl (m + 2)]
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [if_pos (by omega : (k + k) % 2 = 0), if_pos (by omega : (k + k + 2) % 2 = 0), zero_add]
          rw [Finset.sum_eq_zero fun j hj => by
            have ⟨_, h2⟩ := Finset.mem_Ico.mp hj; rw [if_neg (by omega)], mul_zero]
        · rw [if_neg (by omega : (2 * k + 1) % 2 ≠ 0), if_neg (by omega : (2 * k + 1 + 2) % 2 ≠ 0),
            show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 2) / 2 = k + 1 by omega]
          have hdiag : ∑ j ∈ Finset.Ico 1 (2 * k + 1 + 1),
              (if j = 2 * k + 1 + 1 - j ∧ 1 ≤ 2 * k + 1 + 1 - j then ((2 * k + 1 + 1 - j : ℕ) : ℝ) / 4 else 0) =
              ((k + 1 : ℕ) : ℝ) / 4 := by
            rw [Finset.sum_eq_single (k + 1)]
            · rw [if_pos ⟨by omega, by omega⟩, show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega]
            · intro j hj hne; have ⟨_, _⟩ := Finset.mem_Ico.mp hj; rw [if_neg (by omega)]
            · intro hmem; simp only [Finset.mem_Ico] at hmem; omega
          rw [hdiag]; push_cast; field_simp [a, ha]; ring
      rwa [heq] at hcomb

/-- **Full-Polynomial Divided-Difference Contraction (Eq. 1 — First Discriminating Test):**
For EVERY real polynomial `v : Polynomial ℝ`, the actual finite centered fluctuation contraction
on `WallInverse.law lam M` converges to `(v'(a) + v'(-a) - (v(a) - v(-a)) / a) / 16`. -/
theorem ordered_second_chord_poly_tendsto (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    (v : Polynomial ℝ) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ 2 *
        ∫ X, WallInverse.second hl X (WallInverse.chord (fun t => v.eval t)) ∂WallInverse.law lam M)
      atTop (𝓝 (endpointContraction (bohrRawRadius lam) (fun t => v.eval t))) := by
  let a := bohrRawRadius lam
  have ha : a ≠ 0 := (radius_pos hl).ne'
  obtain ⟨c, hc⟩ := exists_poly_cheb_expansion ha v
  let d := v.natDegree
  have hv_fun : (fun t => v.eval t) = fun t => ∑ k ∈ Finset.range (d + 1), c k * chebTraceMode lam k t :=
    funext hc
  have hderiv_sum : ∀ x, deriv (fun t => v.eval t) x =
      ∑ k ∈ Finset.range (d + 1), c k * deriv (chebTraceMode lam k) x := fun x => by
    rw [hv_fun]
    have hd : HasDerivAt (fun t => ∑ k ∈ Finset.range (d + 1), c k * chebTraceMode lam k t)
        (∑ k ∈ Finset.range (d + 1), c k * deriv (chebTraceMode lam k) x) x := by
      simpa using HasDerivAt.fun_sum (u := Finset.range (d + 1)) fun k _ =>
        (((chebTraceMode_contDiff lam k 1).differentiable one_ne_zero x).hasDerivAt).const_mul (c k)
    exact hd.deriv
  have hchord_sum : ∀ x y, WallInverse.chord (fun t => v.eval t) x y =
      ∑ k ∈ Finset.range (d + 1), c k * WallInverse.chord (chebTraceMode lam k) x y := fun x y => by
    unfold WallInverse.chord; simp_rw [hderiv_sum]
    have hi : ∀ k ∈ Finset.range (d + 1),
        Integrable (fun t => c k * deriv (chebTraceMode lam k) (WallInverse.line x y t)) seg := fun k _ =>
      on_seg.int (continuous_const.mul (((chebTraceMode_contDiff lam k 1).continuous_deriv le_rfl).comp
        (by unfold WallInverse.line; fun_prop)))
    rw [integral_finset_sum _ hi]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hRHS_sum : endpointContraction a (fun t => v.eval t) =
      ∑ k ∈ Finset.range (d + 1), c k * endpointContraction a (chebTraceMode lam k) := by
    unfold endpointContraction
    rw [hderiv_sum a, hderiv_sum (-a), hv_fun, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hLHS_eq : ∀ᶠ M : ℕ in atTop,
      (M : ℝ) ^ 2 * (∫ X, WallInverse.second hl X (WallInverse.chord (fun t => v.eval t)) ∂WallInverse.law lam M) =
        ∑ k ∈ Finset.range (d + 1), c k *
          ((M : ℝ) ^ 2 * ∫ X, WallInverse.second hl X (WallInverse.chord (chebTraceMode lam k)) ∂WallInverse.law lam M) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    have hpt : ∀ X : Fin M → ℝ,
        WallInverse.second hl X (WallInverse.chord (fun t => v.eval t)) =
          ∑ k ∈ Finset.range (d + 1), c k * WallInverse.second hl X (WallInverse.chord (chebTraceMode lam k)) := fun X => by
      have hc_k : ∀ k ∈ Finset.range (d + 1),
          Continuous (Function.uncurry fun x y => c k * WallInverse.chord (chebTraceMode lam k) x y) :=
        fun k _ => continuous_const.mul (chord_cont (chebTraceMode_contDiff lam k 1))
      rw [show WallInverse.chord (fun t => v.eval t) =
            fun x y => ∑ k ∈ Finset.range (d + 1), c k * WallInverse.chord (chebTraceMode lam k) x y
          from funext fun x => funext fun y => hchord_sum x y,
        second_finset_sum _ hl (by omega) X _ hc_k]
      exact Finset.sum_congr rfl fun k _ => second_smul hl X (c k) _
    simp_rw [hpt]
    have hi : ∀ k ∈ Finset.range (d + 1),
        Integrable (fun X => c k * WallInverse.second hl X (WallInverse.chord (chebTraceMode lam k)))
          (WallInverse.law lam M) := fun k _ =>
      (wall_int hl hM (second_cont hl M (chebTraceMode_contDiff lam k 1))).const_mul (c k)
    rw [integral_finset_sum _ hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; ring
  rw [tendsto_congr' hLHS_eq, hRHS_sum]
  exact tendsto_finset_sum _ fun k _ => (ordered_second_chord_chebTraceMode_tendsto bey hl k).const_mul (c k)

end PolynomialContraction

end SixBirdsBH.Replica.Gravitational.PacketWard
