import SixBirdsBH.Replica.Gravitational.WallExclusion
import SixBirdsBH.Replica.Gravitational.PinchKernel
import SixBirdsBH.Replica.Gravitational.MarkedBand
import SixBirdsBH.Replica.CanonicalQBankMehlerReturn
import SixBirdsBH.Replica.Gravitational.WallWidthInverse

/-! General-parameter `q`-Mehler kernel regularity, normalization, lower/upper/displacement
bounds for `0 < b ≤ 1`, and literal `physicalSwapRates` symmetry, stochasticity, lower bound,
and cell-integrated displacement estimates, reusing `Pinch`, `CanonicalQMehlerEigen`,
`CanonicalQBankMehlerReturn`, `MarkedLimit`, and `WallInverse`. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology BigOperators Interval
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 650000

local instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

section MehlerCircleAndRegularity

/-- Angle lift `x ↦ canonicalQEdgeAngle lam (arccos (x / a) / lam)` sending `[-a, a]` continuously
onto `CanonicalHalfAngle` as a right inverse of `Pinch.coord hl`. -/
def mehlerLift (lam x : ℝ) : CanonicalHalfAngle :=
  canonicalQEdgeAngle lam (Real.arccos (x / bohrRawRadius lam) / lam)

theorem continuous_mehlerLift (lam : ℝ) : Continuous (mehlerLift lam) := by
  unfold mehlerLift canonicalQEdgeAngle
  refine (AddCircle.continuous_mk' _).comp ?_
  exact continuous_const.mul ((Real.continuous_arccos.comp (continuous_id.div_const _)).div_const _)

theorem coord_mehlerLift {lam : ℝ} (hl : 0 < lam) {x : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (Pinch.coord hl (mehlerLift lam x)).val = x := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  unfold mehlerLift
  rw [Pinch.coord_angle hl]
  change bohrRawRadius lam * Real.cos (lam * (Real.arccos (x / bohrRawRadius lam) / lam)) = x
  rw [mul_div_cancel₀ _ hl.ne']
  have hmem : x / bohrRawRadius lam ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ ha, div_le_iff₀ ha]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Real.cos_arccos hmem.1 hmem.2, mul_div_cancel₀ _ ha.ne']

/-- Exact general-`r` identification of `mehlerKernel` with `canonicalQCircleMehler`,
generalizing `Pinch.kernel` from `r = q²` to arbitrary `r : ℝ`. -/
theorem mehlerKernel_eq_circle {lam : ℝ} (hl : 0 < lam) (r : ℝ)
    (θ φ : CanonicalHalfAngle) :
    canonicalQCircleMehler lam r θ φ =
      (mehlerKernel lam r (Pinch.coord hl θ).val (Pinch.coord hl φ).val : ℂ) := by
  simp only [canonicalQCircleMehler, canonicalQCircleGenerator, mehlerKernel,
    Complex.ofReal_div, Pinch.numerator hl r, ← Pinch.denom hl θ φ r]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

theorem mehlerKernel_symm (lam r x y : ℝ) :
    mehlerKernel lam r x y = mehlerKernel lam r y x := by
  unfold mehlerKernel
  dsimp only
  congr 1
  refine tprod_congr fun j => ?_
  unfold bohrMehlerDenomFactor
  ring

theorem mehlerKernel_continuousOn {lam r : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ContinuousOn (Function.uncurry (mehlerKernel lam r))
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let h : ℝ × ℝ → CanonicalHalfAngle × CanonicalHalfAngle :=
    fun p => (mehlerLift lam p.1, mehlerLift lam p.2)
  have hh_cont : Continuous h :=
    ((continuous_mehlerLift lam).comp continuous_fst).prodMk
      ((continuous_mehlerLift lam).comp continuous_snd)
  have hmc : Continuous (Function.uncurry (canonicalQCircleMehler (T := 2 * Real.pi) lam r)) :=
    canonical_q_circle_mehler_continuous (T := 2 * Real.pi) lam r hl hr₀ hr₁
  let g : ℝ × ℝ → ℝ := fun p =>
    (Function.uncurry (canonicalQCircleMehler (T := 2 * Real.pi) lam r) (h p)).re
  have hg_cont : Continuous g := Complex.continuous_re.comp (hmc.comp hh_cont)
  refine hg_cont.continuousOn.congr fun p hp => ?_
  dsimp only [Function.uncurry, g, h]
  rw [mehlerKernel_eq_circle hl r (mehlerLift lam p.1) (mehlerLift lam p.2), Complex.ofReal_re,
    coord_mehlerLift hl hp.1, coord_mehlerLift hl hp.2]

theorem mehlerKernel_continuousOn_right {lam r : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    ContinuousOn (fun y => mehlerKernel lam r x y)
      (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  have h := (mehlerKernel_continuousOn hl hr₀ hr₁).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun y hy => ⟨hx, hy⟩)
  exact h

/-- Normalization `∫ y, mehlerKernel lam r x y ∂(qLaw hl) = 1` for all `0 ≤ r < 1` and `x ∈ [-a, a]`,
derived from `canonical_q_circle_mehler_eigen` at degree `0`, `Pinch.fold`, and `SourceLimit.mass_identity`. -/
theorem mehlerKernel_integral_eq_one {lam r : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    (∫ y, mehlerKernel lam r x y ∂(qLaw hl : Measure ℝ)) = 1 := by
  let θ := mehlerLift lam x
  have hθ : (Pinch.coord hl θ).val = x := coord_mehlerLift hl hx
  have heig := canonical_q_circle_mehler_eigen (T := 2 * Real.pi) lam r hl hr₀ hr₁ θ 0
  have hH0 : ∀ φ : CanonicalHalfAngle, canonicalQNormalizedHermite lam 0 φ = 1 := fun φ => by
    simp [canonicalQNormalizedHermite, canonicalQInversePrefix, canonicalQPochhammerPrefix,
      canonical_q_hermite_circle_zero]
  simp only [Nat.cast_zero, hH0, pow_zero, mul_one] at heig
  -- Express integrand as `(wgt lam φ * mehlerKernel lam r x (coord hl φ).val : ℂ)`
  have hcast : ∀ φ : CanonicalHalfAngle,
      canonicalQCircleWeight lam φ * canonicalQCircleMehler lam r θ φ =
        ((Pinch.wgt lam φ * mehlerKernel lam r x (Pinch.coord hl φ).val : ℝ) : ℂ) := fun φ => by
    rw [← Pinch.wgt_cast hl φ, mehlerKernel_eq_circle hl r θ φ, hθ, Complex.ofReal_mul]
  simp_rw [hcast] at heig
  let f : Cell lam → ℝ := fun y => mehlerKernel lam r x y.val
  have hf_cont : Continuous f :=
    (mehlerKernel_continuousOn_right hl hr₀ hr₁ hx).comp_continuous continuous_subtype_val
      (fun y => y.2)
  have hint_c : Integrable (fun φ : CanonicalHalfAngle =>
      ((Pinch.wgt lam φ * mehlerKernel lam r x (Pinch.coord hl φ).val : ℝ) : ℂ)) AddCircle.haarAddCircle := by
    have hcont_r : Continuous (fun φ : CanonicalHalfAngle =>
        Pinch.wgt lam φ * f (Pinch.coord hl φ)) :=
      (Pinch.wgt_cont hl).mul (hf_cont.comp (Pinch.coord_cont hl))
    exact (Complex.continuous_ofReal.comp hcont_r).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : (∫ φ : CanonicalHalfAngle,
      Pinch.wgt lam φ * mehlerKernel lam r x (Pinch.coord hl φ).val ∂AddCircle.haarAddCircle) = 1 := by
    have h1 := congrArg Complex.re heig
    change Complex.reCLM (∫ φ : CanonicalHalfAngle,
      ((Pinch.wgt lam φ * mehlerKernel lam r x (Pinch.coord hl φ).val : ℝ) : ℂ) ∂AddCircle.haarAddCircle) = 1 at h1
    rw [← Complex.reCLM.integral_comp_comm hint_c] at h1
    simpa [Complex.reCLM_apply] using h1
  have hfold := Pinch.fold hl (f := f) hf_cont
  have hmass := SourceLimit.mass_identity hl ⟨f, hf_cont⟩
  have hae : (fun y : ℝ => (⟨f, hf_cont⟩ : SingleTest lam) (SourceLimit.point hl y)) =ᵐ[(qLaw hl : Measure ℝ)]
      fun y => mehlerKernel lam r x y := by
    filter_upwards [SourceLimit.supported hl] with y hy
    change mehlerKernel lam r x (SourceLimit.point hl y).val = mehlerKernel lam r x y
    have hy' : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := abs_le.mp hy
    rw [SourceLimit.point, Set.projIcc_of_mem _ hy']
  rw [← integral_congr_ae hae, hmass]
  change (∫ y : Cell lam, f y ∂bohrRawQProbabilityMeasure lam) = 1
  rw [← hfold]
  exact hre

end MehlerCircleAndRegularity

section QuantitativeMehlerBounds

/-- Exact algebraic factorization of the leading q-Mehler denominator factor:
`ω_r(s, t) = 4 r² (s - t)² + (1 - r)² ((1 + r)² - 4 r s t)`. -/
theorem bohrMehlerDenomFactor_eq_sq_add (r s t : ℝ) :
    bohrMehlerDenomFactor r s t =
      4 * r ^ 2 * (s - t) ^ 2 + (1 - r) ^ 2 * ((1 + r) ^ 2 - 4 * r * s * t) := by
  unfold bohrMehlerDenomFactor
  ring

theorem bohrMehlerDenomFactor_lower_parts {r s t : ℝ} (hr₀ : 0 ≤ r) (_hr₁ : r ≤ 1)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    4 * r ^ 2 * (s - t) ^ 2 ≤ bohrMehlerDenomFactor r s t ∧
    (1 - r) ^ 4 ≤ bohrMehlerDenomFactor r s t ∧
    bohrMehlerDenomFactor r s t ≤ (1 + r) ^ 4 := by
  have hst : |s * t| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg t]
  have hst1 : s * t ≤ 1 := (abs_le.mp hst).2
  have hst2 : -1 ≤ s * t := (abs_le.mp hst).1
  have hmid : (1 - r) ^ 2 ≤ (1 + r) ^ 2 - 4 * r * s * t := by nlinarith
  have hmid0 : 0 ≤ (1 + r) ^ 2 - 4 * r * s * t := le_trans (sq_nonneg _) hmid
  refine ⟨?_, ?_, ?_⟩
  · rw [bohrMehlerDenomFactor_eq_sq_add]
    linarith [mul_nonneg (sq_nonneg (1 - r)) hmid0]
  · rw [bohrMehlerDenomFactor_eq_sq_add]
    have h1 : (1 - r) ^ 4 ≤ (1 - r) ^ 2 * ((1 + r) ^ 2 - 4 * r * s * t) := by
      calc (1 - r) ^ 4 = (1 - r) ^ 2 * (1 - r) ^ 2 := by ring
        _ ≤ (1 - r) ^ 2 * ((1 + r) ^ 2 - 4 * r * s * t) :=
            mul_le_mul_of_nonneg_left hmid (sq_nonneg _)
    have h2 : 0 ≤ 4 * r ^ 2 * (s - t) ^ 2 := by positivity
    linarith
  · -- Upper bound `(1 + r)^4`: rewrite via `θ = arccos s, φ = arccos t`
    let θ := Real.arccos s
    let φ := Real.arccos t
    have hθ : Real.cos θ = s := Real.cos_arccos (abs_le.mp hs).1 (abs_le.mp hs).2
    have hφ : Real.cos φ = t := Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2
    have htrig : bohrMehlerDenomFactor r (Real.cos θ) (Real.cos φ) =
        (1 - 2 * r * Real.cos (θ + φ) + r ^ 2) * (1 - 2 * r * Real.cos (θ - φ) + r ^ 2) := by
      have hsum : Real.cos (θ + φ) + Real.cos (θ - φ) = 2 * Real.cos θ * Real.cos φ := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have hprod : Real.cos (θ + φ) * Real.cos (θ - φ) = Real.cos θ ^ 2 + Real.cos φ ^ 2 - 1 := by
        rw [Real.cos_add, Real.cos_sub]
        nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ]
      unfold bohrMehlerDenomFactor
      calc (1 - r ^ 2) ^ 2 - 4 * r * (1 + r ^ 2) * Real.cos θ * Real.cos φ +
              4 * r ^ 2 * (Real.cos θ ^ 2 + Real.cos φ ^ 2)
          = (1 + r ^ 2) ^ 2 - 2 * r * (1 + r ^ 2) * (2 * Real.cos θ * Real.cos φ) +
              4 * r ^ 2 * (Real.cos θ ^ 2 + Real.cos φ ^ 2 - 1) := by ring
        _ = (1 + r ^ 2) ^ 2 - 2 * r * (1 + r ^ 2) * (Real.cos (θ + φ) + Real.cos (θ - φ)) +
              4 * r ^ 2 * (Real.cos (θ + φ) * Real.cos (θ - φ)) := by rw [hsum, hprod]
        _ = (1 - 2 * r * Real.cos (θ + φ) + r ^ 2) * (1 - 2 * r * Real.cos (θ - φ) + r ^ 2) := by
              ring
    rw [← hθ, ← hφ, htrig]
    have ha1 : 0 ≤ 1 - 2 * r * Real.cos (θ + φ) + r ^ 2 := by
      nlinarith [Real.cos_le_one (θ + φ), sq_nonneg (1 - r)]
    have ha2 : 1 - 2 * r * Real.cos (θ + φ) + r ^ 2 ≤ (1 + r) ^ 2 := by
      nlinarith [Real.neg_one_le_cos (θ + φ)]
    have hb1 : 0 ≤ 1 - 2 * r * Real.cos (θ - φ) + r ^ 2 := by
      nlinarith [Real.cos_le_one (θ - φ), sq_nonneg (1 - r)]
    have hb2 : 1 - 2 * r * Real.cos (θ - φ) + r ^ 2 ≤ (1 + r) ^ 2 := by
      nlinarith [Real.neg_one_le_cos (θ - φ)]
    calc (1 - 2 * r * Real.cos (θ + φ) + r ^ 2) * (1 - 2 * r * Real.cos (θ - φ) + r ^ 2)
        ≤ (1 + r) ^ 2 * (1 + r) ^ 2 := mul_le_mul ha2 hb2 hb1 (sq_nonneg _)
      _ = (1 + r) ^ 4 := by ring

/-- Positive infinite product `(-1; q)_∞ = ∏' n, (1 + q^n)` for `q = exp(-lam)`. -/
def qPlusPochhammer (lam : ℝ) : ℝ :=
  ∏' n : ℕ, (1 + (canonicalHeatQ lam) ^ n)

theorem qPlusPochhammer_ge_one {lam : ℝ} (hl : 0 < lam) : 1 ≤ qPlusPochhammer lam := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : ∀ n : ℕ, 0 < 1 + q ^ n := fun n => by positivity
  have hlog : Summable fun n : ℕ => Real.log (1 + q ^ n) :=
    Real.summable_log_one_add_of_summable (summable_geometric_of_lt_one hq0.le hq1)
  unfold qPlusPochhammer
  change 1 ≤ ∏' n : ℕ, (1 + q ^ n)
  rw [← Real.rexp_tsum_eq_tprod hpos hlog, Real.one_le_exp_iff]
  exact tsum_nonneg fun n => Real.log_nonneg (by linarith [pow_nonneg hq0.le n])

theorem qPlusPochhammer_pos {lam : ℝ} (hl : 0 < lam) : 0 < qPlusPochhammer lam :=
  lt_of_lt_of_le zero_lt_one (qPlusPochhammer_ge_one hl)

/-- Exact lower-bound constant `c_q = (1 - e⁻²) (q; q)_∞ / (-1; q)_∞⁴`. -/
def mehlerLowerConst (lam : ℝ) : ℝ :=
  (1 - Real.exp (-2)) * canonicalHeatPochhammer lam / (qPlusPochhammer lam) ^ 4

/-- Upper-bound constant `C_q = 2 / ((1 - e⁻¹)⁴ (q; q)_∞⁴)`. -/
def mehlerUpperConst (lam : ℝ) : ℝ :=
  2 / ((1 - Real.exp (-1)) ^ 4 * (canonicalHeatPochhammer lam) ^ 4)

/-- Displacement constant `C'_q = a² e² / (2 (q; q)_∞⁴)`. -/
def mehlerDispConst (lam : ℝ) : ℝ :=
  (bohrRawRadius lam) ^ 2 * Real.exp 2 / (2 * (canonicalHeatPochhammer lam) ^ 4)

theorem mehlerLowerConst_pos {lam : ℝ} (hl : 0 < lam) : 0 < mehlerLowerConst lam := by
  have h1 : 0 < 1 - Real.exp (-2) := by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have h2 : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have h3 : 0 < qPlusPochhammer lam := qPlusPochhammer_pos hl
  unfold mehlerLowerConst; positivity

theorem mehlerUpperConst_pos {lam : ℝ} (hl : 0 < lam) : 0 < mehlerUpperConst lam := by
  have h1 : 0 < 1 - Real.exp (-1) := by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have h2 : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  unfold mehlerUpperConst; positivity

theorem mehlerDispConst_pos {lam : ℝ} (hl : 0 < lam) : 0 < mehlerDispConst lam := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have h2 : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  unfold mehlerDispConst; positivity

private theorem tprod_le_of_le {f g : ℕ → ℝ}
    (hf : ∀ n, 0 < f n) (hg : ∀ n, 0 < g n)
    (hlf : Summable fun n => Real.log (f n)) (hlg : Summable fun n => Real.log (g n))
    (hle : ∀ n, f n ≤ g n) : (∏' n, f n) ≤ (∏' n, g n) := by
  rw [← Real.rexp_tsum_eq_tprod hf hlf, ← Real.rexp_tsum_eq_tprod hg hlg]
  exact Real.exp_le_exp.mpr (hlf.tsum_le_tsum (fun n => Real.log_le_log (hf n) (hle n)) hlg)

private theorem tprod_split_zero {f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    (hlf : Summable fun n => Real.log (f n)) :
    (∏' n : ℕ, f n) = f 0 * (∏' n : ℕ, f (n + 1)) := by
  have hlf1 : Summable fun n : ℕ => Real.log (f (n + 1)) :=
    (summable_nat_add_iff 1).mpr hlf
  rw [← Real.rexp_tsum_eq_tprod hf hlf, ← Real.rexp_tsum_eq_tprod (fun n => hf (n + 1)) hlf1,
    hlf.tsum_eq_zero_add, Real.exp_add, Real.exp_log (hf 0)]

private theorem mehler_prod_bounds {lam r x y : ℝ} (hl : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam) :
    let q := canonicalHeatQ lam
    let s := x / bohrRawRadius lam
    let t := y / bohrRawRadius lam
    ((1 - r ^ 2) * canonicalHeatPochhammer lam ≤ ∏' j : ℕ, (1 - r ^ 2 * q ^ j)) ∧
    ((∏' j : ℕ, (1 - r ^ 2 * q ^ j)) ≤ 1 - r ^ 2) ∧
    (bohrMehlerDenomFactor r s t * (canonicalHeatPochhammer lam) ^ 4 ≤
      ∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) s t) ∧
    ((∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) s t) ≤ (qPlusPochhammer lam) ^ 4) := by
  intro q s t
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : |s| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hx
  have ht : |t| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hy
  have hnum_pos : ∀ j : ℕ, 0 < 1 - r ^ 2 * q ^ j := fun j => by
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hqj : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
    nlinarith [pow_nonneg hq0.le j]
  have hnum_sum : Summable fun j : ℕ => Real.log (1 - r ^ 2 * q ^ j) := by
    have h1 : Summable fun j : ℕ => -(r ^ 2 * q ^ j) :=
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (r ^ 2)).neg
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable h1
  have hq_pos : ∀ n : ℕ, 0 < 1 - q ^ (n + 1) := fun n => by
    have := pow_lt_one₀ hq0.le hq1 (by omega : n + 1 ≠ 0); linarith
  have hq_sum : Summable fun n : ℕ => Real.log (1 - q ^ (n + 1)) := by
    have h1 : Summable fun n : ℕ => -(q ^ (n + 1)) := by
      simpa [pow_succ] using ((summable_geometric_of_lt_one hq0.le hq1).mul_right q).neg
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable h1
  have hqp_pos : ∀ j : ℕ, 0 < 1 + q ^ j := fun j => by positivity
  have hqp_sum : Summable fun j : ℕ => Real.log (1 + q ^ j) :=
    Real.summable_log_one_add_of_summable (summable_geometric_of_lt_one hq0.le hq1)
  have hden_bds : ∀ j : ℕ,
      (1 - r * q ^ j) ^ 4 ≤ bohrMehlerDenomFactor (r * q ^ j) s t ∧
      bohrMehlerDenomFactor (r * q ^ j) s t ≤ (1 + r * q ^ j) ^ 4 := fun j => by
    have hu0 : 0 ≤ r * q ^ j := mul_nonneg hr₀ (pow_nonneg hq0.le j)
    have hu1 : r * q ^ j ≤ 1 := by nlinarith [pow_le_one₀ hq0.le hq1.le (n := j)]
    exact ⟨(bohrMehlerDenomFactor_lower_parts hu0 hu1 hs ht).2.1,
      (bohrMehlerDenomFactor_lower_parts hu0 hu1 hs ht).2.2⟩
  have hden_pos : ∀ j : ℕ, 0 < bohrMehlerDenomFactor (r * q ^ j) s t := fun j => by
    have hu1 : r * q ^ j < 1 := by
      have hqj : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
      nlinarith [pow_nonneg hq0.le j]
    exact lt_of_lt_of_le (pow_pos (sub_pos.mpr hu1) 4) (hden_bds j).1
  have hden_sum : Summable fun j : ℕ => Real.log (bohrMehlerDenomFactor (r * q ^ j) s t) := by
    have hlo_sum : Summable fun j : ℕ => Real.log ((1 - r * q ^ j) ^ 4) := by
      have hs1 : Summable fun j : ℕ => Real.log (1 - r * q ^ j) := by
        have h1 : Summable fun j : ℕ => -(r * q ^ j) :=
          ((summable_geometric_of_lt_one hq0.le hq1).mul_left r).neg
        simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable h1
      simpa only [Real.log_pow, Nat.cast_ofNat] using hs1.mul_left 4
    have hhi_sum : Summable fun j : ℕ => Real.log ((1 + r * q ^ j) ^ 4) := by
      have hs1 : Summable fun j : ℕ => Real.log (1 + r * q ^ j) :=
        Real.summable_log_one_add_of_summable ((summable_geometric_of_lt_one hq0.le hq1).mul_left r)
      simpa only [Real.log_pow, Nat.cast_ofNat] using hs1.mul_left 4
    have hdom : Summable fun j : ℕ =>
        |Real.log ((1 - r * q ^ j) ^ 4)| + |Real.log ((1 + r * q ^ j) ^ 4)| :=
      hlo_sum.abs.add hhi_sum.abs
    refine Summable.of_norm_bounded hdom fun j => ?_
    have hu1 : r * q ^ j < 1 := by nlinarith [pow_le_one₀ hq0.le hq1.le (n := j), pow_nonneg hq0.le j]
    have hl1 : Real.log ((1 - r * q ^ j) ^ 4) ≤ Real.log (bohrMehlerDenomFactor (r * q ^ j) s t) :=
      Real.log_le_log (pow_pos (sub_pos.mpr hu1) 4) (hden_bds j).1
    have hl2 : Real.log (bohrMehlerDenomFactor (r * q ^ j) s t) ≤ Real.log ((1 + r * q ^ j) ^ 4) :=
      Real.log_le_log (hden_pos j) (hden_bds j).2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ((1 - r * q ^ j) ^ 4)), abs_nonneg (Real.log ((1 + r * q ^ j) ^ 4))]
    · linarith [le_abs_self (Real.log ((1 + r * q ^ j) ^ 4)), abs_nonneg (Real.log ((1 - r * q ^ j) ^ 4))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Numerator lower bound: `(1 - r^2) * (q; q)_∞ ≤ ∏ (1 - r^2 q^j)`
    rw [tprod_split_zero hnum_pos hnum_sum, pow_zero, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by nlinarith)
    change (∏' n : ℕ, (1 - q ^ (n + 1))) ≤ ∏' n : ℕ, (1 - r ^ 2 * q ^ (n + 1))
    refine tprod_le_of_le hq_pos (fun n => hnum_pos (n + 1)) hq_sum
      ((summable_nat_add_iff 1).mpr hnum_sum) fun n => ?_
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg hq0.le (n + 1)]
  · -- Numerator upper bound: `∏ (1 - r^2 q^j) ≤ 1 - r^2`
    rw [tprod_split_zero hnum_pos hnum_sum, pow_zero, mul_one]
    have htail_le : (∏' n : ℕ, (1 - r ^ 2 * q ^ (n + 1))) ≤ 1 := by
      rw [← Real.rexp_tsum_eq_tprod (fun n => hnum_pos (n + 1))
        ((summable_nat_add_iff 1).mpr hnum_sum), Real.exp_le_one_iff]
      exact tsum_nonpos fun n =>
        Real.log_nonpos (hnum_pos (n + 1)).le (by nlinarith [pow_nonneg hq0.le (n + 1)])
    exact mul_le_of_le_one_right (by nlinarith) htail_le
  · -- Denominator lower bound: `ω_r(s, t) * (q; q)_∞^4 ≤ ∏ ω_{r q^j}(s, t)`
    rw [tprod_split_zero hden_pos hden_sum, pow_zero, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by
      have := hden_pos 0; simp only [pow_zero, mul_one] at this; exact this.le)
    have hq4 : (canonicalHeatPochhammer lam) ^ 4 = ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 4 := by
      have h4sum : Summable fun n : ℕ => Real.log ((1 - q ^ (n + 1)) ^ 4) := by
        simpa only [Real.log_pow, Nat.cast_ofNat] using hq_sum.mul_left 4
      rw [canonicalHeatPochhammer, ← Real.rexp_tsum_eq_tprod hq_pos hq_sum,
        ← Real.rexp_tsum_eq_tprod (fun n => pow_pos (hq_pos n) 4) h4sum, ← Real.exp_nat_mul]
      congr 1
      simp_rw [Real.log_pow, Nat.cast_ofNat, tsum_mul_left]
    rw [hq4]
    refine tprod_le_of_le (fun n => pow_pos (hq_pos n) 4) (fun n => hden_pos (n + 1))
      (by simpa only [Real.log_pow, Nat.cast_ofNat] using hq_sum.mul_left 4)
      ((summable_nat_add_iff 1).mpr hden_sum) fun n => ?_
    refine le_trans ?_ (hden_bds (n + 1)).1
    exact pow_le_pow_left₀ (hq_pos n).le (by nlinarith [pow_nonneg hq0.le (n + 1)]) 4
  · -- Denominator upper bound: `∏ ω_{r q^j}(s, t) ≤ (-1; q)_∞^4`
    have hqp4 : (qPlusPochhammer lam) ^ 4 = ∏' j : ℕ, (1 + q ^ j) ^ 4 := by
      have h4sum : Summable fun j : ℕ => Real.log ((1 + q ^ j) ^ 4) := by
        simpa only [Real.log_pow, Nat.cast_ofNat] using hqp_sum.mul_left 4
      rw [qPlusPochhammer, ← Real.rexp_tsum_eq_tprod hqp_pos hqp_sum,
        ← Real.rexp_tsum_eq_tprod (fun j => pow_pos (hqp_pos j) 4) h4sum, ← Real.exp_nat_mul]
      congr 1
      simp_rw [Real.log_pow, Nat.cast_ofNat, tsum_mul_left]
    rw [hqp4]
    refine tprod_le_of_le hden_pos (fun j => pow_pos (hqp_pos j) 4) hden_sum
      (by simpa only [Real.log_pow, Nat.cast_ofNat] using hqp_sum.mul_left 4) fun j => ?_
    refine (hden_bds j).2.trans ?_
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [pow_nonneg hq0.le j]) 4

/-- Pointwise lower bound `c_q * b ≤ k_b(x, y)` for `0 < b ≤ 1` and `x, y ∈ [-a, a]`. -/
theorem mehlerKernel_ge_lower {lam b x y : ℝ} (hl : 0 < lam) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam) :
    mehlerLowerConst lam * b ≤ mehlerKernel lam (Real.exp (-b)) x y := by
  have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨hnum_lo, _, hden_lo, hden_hi⟩ := mehler_prod_bounds hl hr₀ hr₁ hx hy
  have hden_pos : 0 < ∏' j : ℕ, bohrMehlerDenomFactor
      (Real.exp (-b) * canonicalHeatQ lam ^ j) (x / bohrRawRadius lam) (y / bohrRawRadius lam) := by
    have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
    have hs : |x / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hx
    have ht : |y / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hy
    have hω : 0 < bohrMehlerDenomFactor (Real.exp (-b)) (x / bohrRawRadius lam) (y / bohrRawRadius lam) :=
      lt_of_lt_of_le (pow_pos (sub_pos.mpr hr₁) 4) (bohrMehlerDenomFactor_lower_parts hr₀ hr₁.le hs ht).2.1
    have hp4 : 0 < (canonicalHeatPochhammer lam) ^ 4 :=
      pow_pos (canonical_heat_pochhammer_range lam hl).1 4
    exact lt_of_lt_of_le (mul_pos hω hp4) hden_lo
  have h1r2 : (1 - Real.exp (-2)) * b ≤ 1 - Real.exp (-b) ^ 2 := by
    have hsq : Real.exp (-b) ^ 2 = Real.exp (-(2 * b)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    exact one_sub_exp_mul_ge (c := 2) hb0.le hb1
  have hPpos : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hQ4pos : 0 < (qPlusPochhammer lam) ^ 4 := pow_pos (qPlusPochhammer_pos hl) 4
  unfold mehlerKernel mehlerLowerConst
  calc (1 - Real.exp (-2)) * canonicalHeatPochhammer lam / (qPlusPochhammer lam) ^ 4 * b
      = ((1 - Real.exp (-2)) * b * canonicalHeatPochhammer lam) / (qPlusPochhammer lam) ^ 4 := by ring
    _ ≤ ((1 - Real.exp (-b) ^ 2) * canonicalHeatPochhammer lam) / (qPlusPochhammer lam) ^ 4 := by
          gcongr
    _ ≤ (∏' j : ℕ, (1 - Real.exp (-b) ^ 2 * canonicalHeatQ lam ^ j)) /
          (∏' j : ℕ, bohrMehlerDenomFactor (Real.exp (-b) * canonicalHeatQ lam ^ j)
            (x / bohrRawRadius lam) (y / bohrRawRadius lam)) :=
          div_le_div₀ ((mul_nonneg (by nlinarith) hPpos.le).trans hnum_lo) hnum_lo hden_pos hden_hi

/-- Pointwise upper bound `k_b(x, y) ≤ C_q * b⁻³` for `0 < b ≤ 1` and `x, y ∈ [-a, a]`. -/
theorem mehlerKernel_le_upper {lam b x y : ℝ} (hl : 0 < lam) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam) :
    mehlerKernel lam (Real.exp (-b)) x y ≤ mehlerUpperConst lam * (b ^ 3)⁻¹ := by
  have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hs : |x / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hx
  have ht : |y / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hy
  obtain ⟨_, hnum_hi, hden_lo, _⟩ := mehler_prod_bounds hl hr₀ hr₁ hx hy
  have h1r2 : 1 - Real.exp (-b) ^ 2 ≤ 2 * b := by
    have hsq : Real.exp (-b) ^ 2 = Real.exp (-(2 * b)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    linarith [Real.add_one_le_exp (-(2 * b))]
  have h1r : (1 - Real.exp (-1)) * b ≤ 1 - Real.exp (-b) := by
    simpa using one_sub_exp_mul_ge (c := 1) hb0.le hb1
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hω : ((1 - Real.exp (-1)) * b) ^ 4 ≤
      bohrMehlerDenomFactor (Real.exp (-b)) (x / bohrRawRadius lam) (y / bohrRawRadius lam) :=
    (pow_le_pow_left₀ (by positivity) h1r 4).trans
      (bohrMehlerDenomFactor_lower_parts hr₀ hr₁.le hs ht).2.1
  have hP4 : 0 < (canonicalHeatPochhammer lam) ^ 4 :=
    pow_pos (canonical_heat_pochhammer_range lam hl).1 4
  have hden_ge : ((1 - Real.exp (-1)) * b) ^ 4 * (canonicalHeatPochhammer lam) ^ 4 ≤
      ∏' j : ℕ, bohrMehlerDenomFactor (Real.exp (-b) * canonicalHeatQ lam ^ j)
        (x / bohrRawRadius lam) (y / bohrRawRadius lam) :=
    (mul_le_mul_of_nonneg_right hω hP4.le).trans hden_lo
  unfold mehlerKernel mehlerUpperConst
  calc (∏' j : ℕ, (1 - Real.exp (-b) ^ 2 * canonicalHeatQ lam ^ j)) /
        (∏' j : ℕ, bohrMehlerDenomFactor (Real.exp (-b) * canonicalHeatQ lam ^ j)
          (x / bohrRawRadius lam) (y / bohrRawRadius lam))
      ≤ (2 * b) / (((1 - Real.exp (-1)) * b) ^ 4 * (canonicalHeatPochhammer lam) ^ 4) :=
          div_le_div₀ (by positivity) (hnum_hi.trans h1r2) (by positivity) hden_ge
    _ = 2 / ((1 - Real.exp (-1)) ^ 4 * (canonicalHeatPochhammer lam) ^ 4) * (b ^ 3)⁻¹ := by
          field_simp [hb0.ne', h1e.ne', (canonical_heat_pochhammer_range lam hl).1.ne']

/-- Pointwise squared-displacement bound `(x - y)² * k_b(x, y) ≤ C'_q * b` for `0 < b ≤ 1`. -/
theorem mehlerKernel_mul_sq_le {lam b x y : ℝ} (hl : 0 < lam) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam) :
    (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y ≤ mehlerDispConst lam * b := by
  by_cases hxy : x = y
  · subst hxy
    simp only [_root_.sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (mehlerDispConst_pos hl).le hb0.le
  · have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
    have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
    have hs : |x / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hx
    have ht : |y / bohrRawRadius lam| ≤ 1 := by rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hy
    obtain ⟨_, hnum_hi, hden_lo, _⟩ := mehler_prod_bounds hl hr₀ hr₁ hx hy
    have h1r2 : 1 - Real.exp (-b) ^ 2 ≤ 2 * b := by
      have hsq : Real.exp (-b) ^ 2 = Real.exp (-(2 * b)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]
      linarith [Real.add_one_le_exp (-(2 * b))]
    have hre : Real.exp (-1) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
    have hω : 4 * (Real.exp (-1)) ^ 2 * ((x - y) / bohrRawRadius lam) ^ 2 ≤
        bohrMehlerDenomFactor (Real.exp (-b)) (x / bohrRawRadius lam) (y / bohrRawRadius lam) := by
      have h1 : 4 * (Real.exp (-1)) ^ 2 * (x / bohrRawRadius lam - y / bohrRawRadius lam) ^ 2 ≤
          4 * (Real.exp (-b)) ^ 2 * (x / bohrRawRadius lam - y / bohrRawRadius lam) ^ 2 := by
        gcongr
      have h2 := h1.trans (bohrMehlerDenomFactor_lower_parts hr₀ hr₁.le hs ht).1
      rwa [← sub_div] at h2
    have hP4 : 0 < (canonicalHeatPochhammer lam) ^ 4 :=
      pow_pos (canonical_heat_pochhammer_range lam hl).1 4
    have hden_ge : 4 * (Real.exp (-1)) ^ 2 * ((x - y) / bohrRawRadius lam) ^ 2 *
        (canonicalHeatPochhammer lam) ^ 4 ≤
        ∏' j : ℕ, bohrMehlerDenomFactor (Real.exp (-b) * canonicalHeatQ lam ^ j)
          (x / bohrRawRadius lam) (y / bohrRawRadius lam) :=
      (mul_le_mul_of_nonneg_right hω hP4.le).trans hden_lo
    have hxy_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hden_lhs_pos : 0 < 4 * (Real.exp (-1)) ^ 2 * ((x - y) / bohrRawRadius lam) ^ 2 *
        (canonicalHeatPochhammer lam) ^ 4 := by
      have : 0 < ((x - y) / bohrRawRadius lam) ^ 2 := by rw [div_pow]; positivity
      positivity
    have hk_le : mehlerKernel lam (Real.exp (-b)) x y ≤
        (2 * b) / (4 * (Real.exp (-1)) ^ 2 * ((x - y) / bohrRawRadius lam) ^ 2 *
          (canonicalHeatPochhammer lam) ^ 4) := by
      unfold mehlerKernel
      exact div_le_div₀ (by positivity) (hnum_hi.trans h1r2) hden_lhs_pos hden_ge
    have he2 : (Real.exp (-1)) ^ 2 * Real.exp 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
    calc (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y
        ≤ (x - y) ^ 2 * ((2 * b) / (4 * (Real.exp (-1)) ^ 2 *
            ((x - y) / bohrRawRadius lam) ^ 2 * (canonicalHeatPochhammer lam) ^ 4)) :=
            mul_le_mul_of_nonneg_left hk_le hxy_pos.le
      _ = (bohrRawRadius lam) ^ 2 * Real.exp 2 / (2 * (canonicalHeatPochhammer lam) ^ 4) * b := by
            rw [div_pow]
            have hne1 : Real.exp (-1) ≠ 0 := (Real.exp_pos _).ne'
            have hne2 : (x - y) ≠ 0 := sub_ne_zero.mpr hxy
            have hne3 : canonicalHeatPochhammer lam ≠ 0 := (canonical_heat_pochhammer_range lam hl).1.ne'
            field_simp [ha.ne', hne1, hne2, hne3]
            rw [mul_assoc, he2]
            norm_num

end QuantitativeMehlerBounds

section PhysicalSwapRatesProperties

theorem qLaw_noAtoms {lam : ℝ} (hl : 0 < lam) : NoAtoms (qLaw hl : Measure ℝ) := by
  refine ⟨fun c => ?_⟩
  change (volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x))) {c} = 0
  rw [withDensity_apply _ (measurableSet_singleton c), Measure.restrict_singleton,
    Real.volume_singleton, zero_smul, lintegral_zero_measure]

theorem qLaw_cell_measure {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D) (i : Fin D) :
    (qLaw hl : Measure ℝ) (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1))) =
      ENNReal.ofReal ((D : ℝ)⁻¹) := by
  haveI := qLaw_noAtoms hl
  have hlt := (WallInverse.adjacent hl hD i).1
  have hint := (WallInverse.adjacent hl hD i).2
  change (volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)))
      (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1))) = _
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hdens_nn : ∀ x, 0 ≤ bohrRawQDensity lam x := fun x => by
    by_cases hx : |x| < bohrRawRadius lam
    · exact ((bohr_raw_q_density_support hl).1.mpr hx).le
    · rw [(bohr_raw_q_density_support hl).2 (le_of_not_gt hx)]
  have hint_eq : (∫ x in Set.Ioc (cut hl hD i.val) (cut hl hD (i.val + 1)),
      bohrRawQDensity lam x) = (D : ℝ)⁻¹ := by
    rwa [← intervalIntegral.integral_of_le hlt.le]
  have hcont : Continuous (bohrRawQDensity lam) := BohrBeyEquilibrium.density_cont hl
  have hinteg : IntegrableOn (bohrRawQDensity lam)
      (Set.Ioc (cut hl hD i.val) (cut hl hD (i.val + 1))) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hinteg (ae_of_all _ fun x => hdens_nn x), hint_eq]

theorem mehlerKernel_inner_integrableOn {lam b : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (j : Fin D) :
    IntegrableOn (fun y => mehlerKernel lam (Real.exp (-b)) x y)
      (Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1))) (qLaw hl : Measure ℝ) := by
  have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub : Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)) ⊆
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun y hy =>
    ⟨(cut_mem hl hD j.val).1.trans hy.1, hy.2.trans (cut_mem hl hD (j.val + 1)).2⟩
  exact ((mehlerKernel_continuousOn_right hl hr₀ hr₁ hx).mono hsub).integrableOn_compact
    isCompact_Icc

theorem mehlerKernel_prod_integrableOn {lam b : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    IntegrableOn (Function.uncurry (mehlerKernel lam (Real.exp (-b))))
      (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)) ×ˢ
        Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)))
      ((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)) := by
  have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub : Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)) ×ˢ
      Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)) ⊆
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    Set.prod_mono
      (fun x hx => ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩)
      (fun y hy => ⟨(cut_mem hl hD j.val).1.trans hy.1, hy.2.trans (cut_mem hl hD (j.val + 1)).2⟩)
  exact ((mehlerKernel_continuousOn hl hr₀ hr₁).mono hsub).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem mehlerKernel_outer_integrableOn {lam b : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    IntegrableOn (fun x => ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
        mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ))
      (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1))) (qLaw hl : Measure ℝ) := by
  have hprod := mehlerKernel_prod_integrableOn hl hb hD i j
  rw [IntegrableOn, ← Measure.prod_restrict] at hprod
  exact hprod.integral_prod_left

/-- Removes the `max ... 0` guard on `physicalSwapRates`, identifying it with the exact
cell-integrated `q`-Mehler double integral. -/
theorem physicalSwapRates_eq_integral {lam b : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    physicalSwapRates lam b D i j =
      (D : ℝ) *
        ∫ x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
          ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
            mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
  have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hqlo (k : Fin D) :
      quantile hl (show (k.val : ℝ) / D ∈ Set.Icc 0 1 by
        constructor <;> [positivity; exact div_le_one_of_le₀
          (by exact_mod_cast k.isLt.le) (Nat.cast_nonneg _)]) = cut hl hD k.val := by
    unfold WallInverse.cut
    have heq : ((k.val : ℝ) / D) = WallInverse.rank hD k.val := by
      unfold WallInverse.rank
      rw [Nat.min_eq_left k.isLt.le]
    congr 1
  have hqhi (k : Fin D) :
      quantile hl (show ((k.val : ℝ) + 1) / D ∈ Set.Icc 0 1 by
        constructor <;> [positivity; exact div_le_one_of_le₀
          (by exact_mod_cast k.isLt) (Nat.cast_nonneg _)]) = cut hl hD (k.val + 1) := by
    unfold WallInverse.cut
    have heq : (((k.val : ℝ) + 1) / D) = WallInverse.rank hD (k.val + 1) := by
      unfold WallInverse.rank
      rw [Nat.min_eq_left k.isLt]; push_cast; rfl
    congr 1
  unfold physicalSwapRates
  rw [dif_pos hl, dif_pos hb, dif_pos hD]
  simp only [hqlo, hqhi]
  refine max_eq_left (mul_nonneg (Nat.cast_nonneg D) ?_)
  refine setIntegral_nonneg measurableSet_Icc fun x hx => ?_
  refine setIntegral_nonneg measurableSet_Icc fun y hy => ?_
  have hx' : |x| ≤ bohrRawRadius lam :=
    abs_le.mpr ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩
  have hy' : |y| ≤ bohrRawRadius lam :=
    abs_le.mpr ⟨(cut_mem hl hD j.val).1.trans hy.1, hy.2.trans (cut_mem hl hD (j.val + 1)).2⟩
  have hxs : |x / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hx'
  have hys : |y / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hy'
  exact (mehlerKernel_pos hl hr₀ hr₁ hxs hys).le

theorem physicalSwapRates_symm (lam b : ℝ) (D : ℕ) (i j : Fin D) :
    physicalSwapRates lam b D i j = physicalSwapRates lam b D j i := by
  by_cases hl : 0 < lam
  · by_cases hb : 0 < b
    · by_cases hD : 0 < D
      · rw [physicalSwapRates_eq_integral hl hb hD i j, physicalSwapRates_eq_integral hl hb hD j i]
        congr 1
        have hprod := mehlerKernel_prod_integrableOn hl hb hD i j
        rw [IntegrableOn, ← Measure.prod_restrict] at hprod
        rw [integral_integral_swap hprod]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
        refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
        exact mehlerKernel_symm lam (Real.exp (-b)) x y
      · unfold physicalSwapRates; simp [hl, hb, hD]
    · unfold physicalSwapRates; simp [hl, hb]
  · unfold physicalSwapRates; simp [hl]

private theorem sum_setIntegral_cells {lam : ℝ} (hl : 0 < lam) {D : ℕ} (hD : 0 < D)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))) :
    (∑ j : Fin D, ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
        f y ∂(qLaw hl : Measure ℝ)) =
      ∫ y, f y ∂(qLaw hl : Measure ℝ) := by
  haveI := qLaw_noAtoms hl
  have hdens_nn : ∀ y, 0 ≤ bohrRawQDensity lam y := fun y => by
    by_cases hy : |y| < bohrRawRadius lam
    · exact ((bohr_raw_q_density_support hl).1.mpr hy).le
    · rw [(bohr_raw_q_density_support hl).2 (le_of_not_gt hy)]
  have hcont_d : Continuous (bohrRawQDensity lam) := BohrBeyEquilibrium.density_cont hl
  have hterm (j : Fin D) :
      (∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)), f y ∂(qLaw hl : Measure ℝ)) =
        ∫ y in cut hl hD j.val..cut hl hD (j.val + 1), f y * bohrRawQDensity lam y := by
    have hlt := (WallInverse.adjacent hl hD j).1
    rw [intervalIntegral.integral_of_le hlt.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    change (∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)), f y
        ∂(volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)))) = _
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (hcont_d.measurable.ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      f measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [ENNReal.toReal_ofReal (hdens_nn y), smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ∫ y in cut hl hD k..cut hl hD (k + 1), f y * bohrRawQDensity lam y) D]
  have hint_step : ∀ k < D,
      IntervalIntegrable (fun y => f y * bohrRawQDensity lam y) volume
        (cut hl hD k) (cut hl hD (k + 1)) := fun k hk' => by
    have hlt := (WallInverse.adjacent hl hD ⟨k, hk'⟩).1
    have hsub : Set.Icc (cut hl hD k) (cut hl hD (k + 1)) ⊆
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun y hy =>
      ⟨(cut_mem hl hD k).1.trans hy.1, hy.2.trans (cut_mem hl hD (k + 1)).2⟩
    exact ((hf.mono hsub).mul hcont_d.continuousOn).intervalIntegrable_of_Icc hlt.le
  rw [intervalIntegral.sum_integral_adjacent_intervals hint_step, WallInverse.cut_zero, cut_last]
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  rw [intervalIntegral.integral_of_le (by linarith : -bohrRawRadius lam ≤ bohrRawRadius lam),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  change (∫ y in Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      f y * bohrRawQDensity lam y) =
    ∫ y, f y ∂(volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)))
  rw [integral_withDensity_eq_integral_toReal_smul (hcont_d.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq_fn : (fun y => (ENNReal.ofReal (bohrRawQDensity lam y)).toReal • f y) =
      fun y => f y * bohrRawQDensity lam y := by
    funext y; rw [ENNReal.toReal_ofReal (hdens_nn y), smul_eq_mul, mul_comm]
  rw [heq_fn]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  rw [(bohr_raw_q_density_support hl).2 (le_of_not_ge fun h => hy (abs_le.mp h)), mul_zero]

/-- Exact row stochasticity `∑_j p_{b,ij} = 1` of the literal `physicalSwapRates`. -/
theorem physicalSwapRates_row_sum {lam b : ℝ} (hl : 0 < lam) (hb : 0 < b)
    {D : ℕ} (hD : 0 < D) (i : Fin D) :
    ∑ j : Fin D, physicalSwapRates lam b D i j = 1 := by
  have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [physicalSwapRates_eq_integral hl hb hD i]
  rw [← Finset.mul_sum, ← integral_finset_sum _ (fun j _ => mehlerKernel_outer_integrableOn hl hb hD i j)]
  have hinner : ∀ x ∈ Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
      (∑ j : Fin D, ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
        mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ)) = 1 := by
    intro x hx
    have hx' : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
      ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩
    rw [sum_setIntegral_cells hl hD (mehlerKernel_continuousOn_right hl hr₀ hr₁ hx'),
      mehlerKernel_integral_eq_one hl hr₀ hr₁ hx']
  rw [setIntegral_congr_fun measurableSet_Icc hinner, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, qLaw_cell_measure hl hD i, ENNReal.toReal_ofReal (by positivity)]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hDr]

/-- Positive uniform lower bound `c_q * b / D ≤ p_{b,ij}` on the literal `physicalSwapRates`. -/
theorem physicalSwapRates_ge_lower {lam b : ℝ} (hl : 0 < lam) (hb0 : 0 < b) (hb1 : b ≤ 1)
    {D : ℕ} (hD : 0 < D) (i j : Fin D) :
    mehlerLowerConst lam * b / D ≤ physicalSwapRates lam b D i j := by
  rw [physicalSwapRates_eq_integral hl hb0 hD i j]
  have hinner : ∀ x ∈ Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
      mehlerLowerConst lam * b * (D : ℝ)⁻¹ ≤
        ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
          mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ) := by
    intro x hx
    have hx' : |x| ≤ bohrRawRadius lam :=
      abs_le.mpr ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩
    have hconst : (∫ _y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
        mehlerLowerConst lam * b ∂(qLaw hl : Measure ℝ)) = mehlerLowerConst lam * b * (D : ℝ)⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD j,
        ENNReal.toReal_ofReal (by positivity), mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (mehlerKernel_inner_integrableOn hl hb0 hD (abs_le.mp hx') j) measurableSet_Icc fun y hy => ?_
    have hy' : |y| ≤ bohrRawRadius lam :=
      abs_le.mpr ⟨(cut_mem hl hD j.val).1.trans hy.1, hy.2.trans (cut_mem hl hD (j.val + 1)).2⟩
    exact mehlerKernel_ge_lower hl hb0 hb1 hx' hy'
  have houter_const : (∫ _x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
      mehlerLowerConst lam * b * (D : ℝ)⁻¹ ∂(qLaw hl : Measure ℝ)) =
      mehlerLowerConst lam * b * (D : ℝ)⁻¹ * (D : ℝ)⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD i,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hle : mehlerLowerConst lam * b * (D : ℝ)⁻¹ * (D : ℝ)⁻¹ ≤
      ∫ x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
        ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
          mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    rw [← houter_const]
    exact setIntegral_mono_on (integrableOn_const (by simp))
      (mehlerKernel_outer_integrableOn hl hb0 hD i j) measurableSet_Icc hinner
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  calc mehlerLowerConst lam * b / D
      = (D : ℝ) * (mehlerLowerConst lam * b * (D : ℝ)⁻¹ * (D : ℝ)⁻¹) := by field_simp [hDr]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg D)

/-- Uniform quantile cell width bound `width hl hD i ≤ C_w * D^(-2/3)` via `WallInverse.inverse_width`. -/
theorem quantile_width_le_pow {lam : ℝ} (hl : 0 < lam) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ {D : ℕ} (hD : 0 < D) (i : Fin D),
      WallInverse.width hl hD i ≤ C_w * (D : ℝ) ^ ((-2 : ℝ) / 3) := by
  obtain ⟨m, hm, hf⟩ := WallInverse.profile_minimum hl
  refine ⟨((lowerScale lam m)⁻¹) ^ (2 / 3 : ℝ), Real.rpow_pos_of_pos (inv_pos.mpr (lowerScale_pos hl hm)) _,
    fun {D} hD i => ?_⟩
  have hlt := (WallInverse.adjacent hl hD i).1
  have hcum : |cumulative lam (cut hl hD (i.val + 1)) - cumulative lam (cut hl hD i.val)| ≤ (D : ℝ)⁻¹ := by
    rw [cut_at hl hD (i.val + 1) i.isLt, cut_at hl hD i.val i.isLt.le]
    have hdiff : ((i.val + 1 : ℕ) : ℝ) / D - (i.val : ℝ) / D = (D : ℝ)⁻¹ := by
      push_cast; field_simp [(Nat.cast_ne_zero.mpr hD.ne')]; ring
    rw [hdiff, abs_of_nonneg (by positivity)]
  have hw := inverse_width hl hm hf (abs_le.mpr (cut_mem hl hD i.val))
    (abs_le.mpr (cut_mem hl hD (i.val + 1))) (Nat.cast_pos.mpr hD) hcum
  rwa [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hw

/-- Cell-integrated squared displacement bound for the literal `physicalSwapRates`:
`(1 / D) * ∑_{i, j} p_{b,ij} (x_i - x_j)² ≤ 3 * C'_q * b + 6 * Δ²` whenever `width hl hD i ≤ Δ`. -/
theorem physicalSwapRates_displacement_sum {lam b Δ : ℝ} (hl : 0 < lam) (hb0 : 0 < b) (hb1 : b ≤ 1)
    {D : ℕ} (hD : 0 < D) (hΔ : ∀ i : Fin D, WallInverse.width hl hD i ≤ Δ) :
    (1 / (D : ℝ)) * ∑ i : Fin D, ∑ j : Fin D,
        physicalSwapRates lam b D i j *
          (classicalLocation hl i - classicalLocation hl j) ^ 2 ≤
      3 * mehlerDispConst lam * b + 6 * Δ ^ 2 := by
  have hterm (i j : Fin D) :
      physicalSwapRates lam b D i j * (classicalLocation hl i - classicalLocation hl j) ^ 2 ≤
        6 * Δ ^ 2 * physicalSwapRates lam b D i j +
        3 * (D : ℝ) *
          ∫ x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
            ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
              (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y
                ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ) := by
    have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
    have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [physicalSwapRates_eq_integral hl hb0 hD i j]
    have hprod := mehlerKernel_prod_integrableOn hl hb0 hD i j
    have hsq_cont : ContinuousOn (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * mehlerKernel lam (Real.exp (-b)) p.1 p.2)
        (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)) ×ˢ
          Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1))) := by
      have hsub : Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)) ×ˢ
          Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)) ⊆
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
            Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
        Set.prod_mono
          (fun x hx => ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩)
          (fun y hy => ⟨(cut_mem hl hD j.val).1.trans hy.1, hy.2.trans (cut_mem hl hD (j.val + 1)).2⟩)
      exact (((continuous_fst.sub continuous_snd).pow 2).continuousOn).mul
        ((mehlerKernel_continuousOn hl hr₀ hr₁).mono hsub)
    have hsq_prod : IntegrableOn (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * mehlerKernel lam (Real.exp (-b)) p.1 p.2)
        (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)) ×ˢ
          Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)))
        ((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)) :=
      hsq_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsq_outer : IntegrableOn (fun x =>
        ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
          (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ))
        (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1))) (qLaw hl : Measure ℝ) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hsq_prod
      exact hsq_prod.integral_prod_left
    have hinner (x : ℝ) (hx : x ∈ Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1))) :
        (∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
            mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ)) *
          (classicalLocation hl i - classicalLocation hl j) ^ 2 ≤
          6 * Δ ^ 2 *
            (∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
              mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ)) +
          3 * (∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
              (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ)) := by
      have hx' := on_cell hl hD i hx
      have hsq_inner : IntegrableOn (fun y => (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y)
          (Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1))) (qLaw hl : Measure ℝ) := by
        have hsub : Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)) ⊆
            Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun y hy =>
          ⟨(cut_mem hl hD j.val).1.trans hy.1, hy.2.trans (cut_mem hl hD (j.val + 1)).2⟩
        exact ((((continuous_const.sub continuous_id).pow 2).continuousOn).mul
          ((mehlerKernel_continuousOn_right hl hr₀ hr₁ (abs_le.mp hx'.1)).mono hsub)).integrableOn_compact
          isCompact_Icc
      have hk_int := mehlerKernel_inner_integrableOn hl hb0 hD (abs_le.mp hx'.1) j
      rw [← integral_mul_const, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hk_int.const_mul _) (hsq_inner.const_mul _)]
      refine setIntegral_mono_on (hk_int.mul_const _)
        ((hk_int.const_mul _).add (hsq_inner.const_mul _)) measurableSet_Icc fun y hy => ?_
      have hy' := on_cell hl hD j hy
      have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
      have hxs : |x / bohrRawRadius lam| ≤ 1 := by
        rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hx'.1
      have hys : |y / bohrRawRadius lam| ≤ 1 := by
        rw [abs_div, abs_of_pos ha]; exact (div_le_one ha).mpr hy'.1
      have hk_nn : 0 ≤ mehlerKernel lam (Real.exp (-b)) x y :=
        (mehlerKernel_pos hl hr₀ hr₁ hxs hys).le
      have hd1 : (classicalLocation hl i - x) ^ 2 ≤ Δ ^ 2 := by
        have h1 : |classicalLocation hl i - x| ≤ Δ := hx'.2.trans (hΔ i)
        have h2 := sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h1) |>.mpr h1
        simpa [sq_abs] using h2
      have hd2 : (y - classicalLocation hl j) ^ 2 ≤ Δ ^ 2 := by
        have h1 : |classicalLocation hl j - y| ≤ Δ := hy'.2.trans (hΔ j)
        have h2 := sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h1) |>.mpr h1
        have h3 : (y - classicalLocation hl j) ^ 2 = (classicalLocation hl j - y) ^ 2 := by ring
        simpa [h3, sq_abs] using h2
      have htri : (classicalLocation hl i - classicalLocation hl j) ^ 2 ≤
          3 * ((classicalLocation hl i - x) ^ 2 + (x - y) ^ 2 + (y - classicalLocation hl j) ^ 2) := by
        have hsplit : classicalLocation hl i - classicalLocation hl j =
            (classicalLocation hl i - x) + (x - y) + (y - classicalLocation hl j) := by ring
        rw [hsplit]
        nlinarith [sq_nonneg ((classicalLocation hl i - x) - (x - y)),
          sq_nonneg ((classicalLocation hl i - x) - (y - classicalLocation hl j)),
          sq_nonneg ((x - y) - (y - classicalLocation hl j))]
      have hpt : (classicalLocation hl i - classicalLocation hl j) ^ 2 ≤
          6 * Δ ^ 2 + 3 * (x - y) ^ 2 := by linarith
      nlinarith
    have houter := setIntegral_mono_on
      ((mehlerKernel_outer_integrableOn hl hb0 hD i j).mul_const _)
      (((mehlerKernel_outer_integrableOn hl hb0 hD i j).const_mul _).add (hsq_outer.const_mul _))
      measurableSet_Icc hinner
    dsimp only [Pi.add_apply] at houter
    rw [integral_mul_const, integral_add ((mehlerKernel_outer_integrableOn hl hb0 hD i j).const_mul _)
      (hsq_outer.const_mul _), integral_const_mul, integral_const_mul] at houter
    have hmul := mul_le_mul_of_nonneg_left houter (Nat.cast_nonneg D)
    linarith
  have hsum1 : (∑ i : Fin D, ∑ j : Fin D,
      physicalSwapRates lam b D i j * (classicalLocation hl i - classicalLocation hl j) ^ 2) ≤
      6 * Δ ^ 2 * (D : ℝ) +
      3 * (D : ℝ) * (mehlerDispConst lam * b) := by
    calc ∑ i : Fin D, ∑ j : Fin D,
            physicalSwapRates lam b D i j * (classicalLocation hl i - classicalLocation hl j) ^ 2
        ≤ ∑ i : Fin D, ∑ j : Fin D,
            (6 * Δ ^ 2 * physicalSwapRates lam b D i j +
              3 * (D : ℝ) *
                ∫ x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
                  ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
                    (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y
                      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (∑ i : Fin D, ∑ j : Fin D, 6 * Δ ^ 2 * physicalSwapRates lam b D i j) +
          (∑ i : Fin D, ∑ j : Fin D,
            3 * (D : ℝ) *
              ∫ x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
                ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
                  (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y
                    ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) := by
            simp_rw [Finset.sum_add_distrib]
      _ ≤ 6 * Δ ^ 2 * (D : ℝ) + 3 * (D : ℝ) * (mehlerDispConst lam * b) := by
            have hA : (∑ i : Fin D, ∑ j : Fin D, 6 * Δ ^ 2 * physicalSwapRates lam b D i j) =
                6 * Δ ^ 2 * (D : ℝ) := by
              have hrow (i : Fin D) :
                  (∑ j : Fin D, 6 * Δ ^ 2 * physicalSwapRates lam b D i j) = 6 * Δ ^ 2 := by
                rw [← Finset.mul_sum, physicalSwapRates_row_sum hl hb0 hD i, mul_one]
              simp_rw [hrow]
              simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hB : (∑ i : Fin D, ∑ j : Fin D,
                3 * (D : ℝ) *
                  ∫ x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
                    ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
                      (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y
                        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) ≤
                3 * (D : ℝ) * (mehlerDispConst lam * b) := by
              have hcell_le (i j : Fin D) :
                  (∫ x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
                    ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
                      (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y
                        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) ≤
                    mehlerDispConst lam * b * (D : ℝ)⁻¹ * (D : ℝ)⁻¹ := by
                have hinner_le (x : ℝ) (hx : x ∈ Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1))) :
                    (∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
                      (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ)) ≤
                      mehlerDispConst lam * b * (D : ℝ)⁻¹ := by
                  have hx' := on_cell hl hD i hx
                  have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
                  have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
                  have hsub : Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)) ⊆
                      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun y hy =>
                    ⟨(cut_mem hl hD j.val).1.trans hy.1, hy.2.trans (cut_mem hl hD (j.val + 1)).2⟩
                  have hint_y : IntegrableOn (fun y => (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y)
                      (Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1))) (qLaw hl : Measure ℝ) :=
                    ((((continuous_const.sub continuous_id).pow 2).continuousOn).mul
                      ((mehlerKernel_continuousOn_right hl hr₀ hr₁ (abs_le.mp hx'.1)).mono hsub)).integrableOn_compact
                      isCompact_Icc
                  have hconst : (∫ _y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
                      mehlerDispConst lam * b ∂(qLaw hl : Measure ℝ)) =
                      mehlerDispConst lam * b * (D : ℝ)⁻¹ := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD j,
                      ENNReal.toReal_ofReal (by positivity), mul_comm]
                  rw [← hconst]
                  exact setIntegral_mono_on hint_y (integrableOn_const (by simp)) measurableSet_Icc
                    fun y hy => mehlerKernel_mul_sq_le hl hb0 hb1 hx'.1 (on_cell hl hD j hy).1
                have hr₀ : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
                have hr₁ : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
                have hsub : Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)) ×ˢ
                    Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)) ⊆
                    Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
                      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
                  Set.prod_mono
                    (fun x hx => ⟨(cut_mem hl hD i.val).1.trans hx.1, hx.2.trans (cut_mem hl hD (i.val + 1)).2⟩)
                    (fun y hy => ⟨(cut_mem hl hD j.val).1.trans hy.1, hy.2.trans (cut_mem hl hD (j.val + 1)).2⟩)
                have hsq_prod : IntegrableOn
                    (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * mehlerKernel lam (Real.exp (-b)) p.1 p.2)
                    (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)) ×ˢ
                      Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)))
                    ((qLaw hl : Measure ℝ).prod (qLaw hl : Measure ℝ)) :=
                  ((((continuous_fst.sub continuous_snd).pow 2).continuousOn).mul
                    ((mehlerKernel_continuousOn hl hr₀ hr₁).mono hsub)).integrableOn_compact
                    (isCompact_Icc.prod isCompact_Icc)
                have hsq_outer : IntegrableOn (fun x =>
                    ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
                      (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y ∂(qLaw hl : Measure ℝ))
                    (Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1))) (qLaw hl : Measure ℝ) := by
                  rw [IntegrableOn, ← Measure.prod_restrict] at hsq_prod
                  exact hsq_prod.integral_prod_left
                have hconst2 : (∫ _x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
                    mehlerDispConst lam * b * (D : ℝ)⁻¹ ∂(qLaw hl : Measure ℝ)) =
                    mehlerDispConst lam * b * (D : ℝ)⁻¹ * (D : ℝ)⁻¹ := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, qLaw_cell_measure hl hD i,
                    ENNReal.toReal_ofReal (by positivity), mul_comm]
                rw [← hconst2]
                exact setIntegral_mono_on hsq_outer (integrableOn_const (by simp)) measurableSet_Icc
                  hinner_le
              calc ∑ i : Fin D, ∑ j : Fin D,
                    3 * (D : ℝ) *
                      ∫ x in Set.Icc (cut hl hD i.val) (cut hl hD (i.val + 1)),
                        ∫ y in Set.Icc (cut hl hD j.val) (cut hl hD (j.val + 1)),
                          (x - y) ^ 2 * mehlerKernel lam (Real.exp (-b)) x y
                            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)
                  ≤ ∑ _i : Fin D, ∑ _j : Fin D,
                      3 * (D : ℝ) * (mehlerDispConst lam * b * (D : ℝ)⁻¹ * (D : ℝ)⁻¹) :=
                    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                      mul_le_mul_of_nonneg_left (hcell_le i j) (by positivity)
                _ = 3 * (D : ℝ) * (mehlerDispConst lam * b) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                    have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
                    field_simp [hDr]
            linarith
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  calc (1 / (D : ℝ)) * ∑ i : Fin D, ∑ j : Fin D,
        physicalSwapRates lam b D i j * (classicalLocation hl i - classicalLocation hl j) ^ 2
      ≤ (1 / (D : ℝ)) * (6 * Δ ^ 2 * (D : ℝ) + 3 * (D : ℝ) * (mehlerDispConst lam * b)) :=
        mul_le_mul_of_nonneg_left hsum1 (by positivity)
    _ = 3 * mehlerDispConst lam * b + 6 * Δ ^ 2 := by field_simp [hDr]; ring

end PhysicalSwapRatesProperties

end SixBirdsBH.Replica.Gravitational.WallFactory
