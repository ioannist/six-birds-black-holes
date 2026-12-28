import SixBirdsBH.Replica.Gravitational.WallChartUniform
import SixBirdsBH.Replica.Gravitational.WallChartWhitening

/-!
# M4B.3b File 4: Actual Physical Raw-Coordinate Comparison, Raw Sensitivity, Growing-Head Whitened Decorrelation, and Combined Physical Response Package

This module bridges the cell-evaluated response map `physMeanMap` (`WallChartTransfer`,
`WallChartConnected`, `WallChartUniform`) to the actual raw-coordinate physical observable
`rawFourCycleObs` on the full product preparation law `effFactoryMeasure`, delivering all four
physical response returns simultaneously on fixed head- and dimension-independent constants
`(r_phys, C_phys, I_s)`:

1. **Section 1 (Wall-Domain Regularity of `orthoQHermite` and Separated Expansion of `nativeGKernel`):**
   Uses clamping of `Real.arccos` in `mehlerLift` to extend the uniform bound and spatial Lipschitz
   bound of `orthoQHermite` to all of `ℝ`, proves `bohrRawWallFactor (canonicalHeatQ lam) < cosh (lam / 4)`,
   establishes the exact 4-factor complex representation of `bohrMehlerDenomFactor` on the entire
   wall box `[-wall lam, wall lam]²`, and expands `nativeGKernel` into an absolutely convergent
   separated Chebyshev power-product series on `[-wall lam, wall lam]²` with explicit sup and
   Lipschitz envelopes.
2. **Section 2 (`rawFourCycleObs4`, Trace-Diagonal `ℓ²` Difference Bound, Worst-Case Ceiling, and Quantile-to-Cell `J^{-2/3}` Bound):**
   Proves the zero-`D`-loss ceiling `C_raw * (h + 1)^{4s + 8}` on `order lam X`, the universal `ℓ²`
   Lipschitz comparison `C_lip * (h + 1)^{4s + 11} * √(D⁻¹ ∑ |X p - Y p|²)` between any two
   wall-ordered configurations `X, Y`, and the uniform `J^{-2/3}` quantile-to-cell bound
   `|classicalLocation hl p - slotRep hl hJ₀ hJ perm p| ≤ quantileWidthConst hl * J^{-2/3}`.
3. **Section 3 (Actual Physical Sample Map, Conditional Expectation `g_D(X, ξ)`, `G_D(X, ξ)`, Full Physical Residual `physRawMeanMap`, Bochner `C²`, and Fubini Conditioning):**
   Defines `sampleRawFourCycle`, `sampleRawFourCycleDeriv1`, `sampleRawFourCycleDeriv2`, the
   conditional raw observables `condRawFourCycle` / `condRawFourCycleDeriv1`, and the full physical
   centered mean map `physRawMeanMap` (explicitly retaining the target term `- D^{-2} • c_target i`),
   proves exact 1st- and 2nd-order Bochner `HasFDerivAt`, Fubini conditioning
   `DF_D^phys(ξ) = ∫ X, G_D(X, ξ) ∂law`, uniform-on-ball `0/1/2`-order comparison against
   `physMeanMap`, and exact `D^{-1 + δ + o(1)}` raw sensitivity of `G_D(X, ξ) - DF_D^phys(ξ)`
   outside `rareParam hl δ D`.
4. **Section 4 (Dependent-Family Growing-Head Whitened Operator Decorrelation):**
   Generalizes `whitenedAug_operator_decorrelation` to a dependent family of Banach spaces
   `E : ℕ → Type*` (such as `E i := HsOp s (hSeq i)`) with eventual envelope and sensitivity
   hypotheses.
5. **Section 5 (Master Combined Physical Response Package `m4b3b_physical_response_package`):**
   Packages all four returns together on one common sample space, schedule, admission event, and
   fixed radius `r_phys > 0`: (i) `‖F_D^phys(0)‖ → 0` retaining `- D^{-2} • c_target`, (ii)
   `‖DF_D^phys(0) - T_{h,θ}‖ → 0` and `‖DF_D^phys(0)⁻¹‖ ≤ 4 I_s`, (iii) uniform physical Hessian
   `‖D²F_D^phys(ξ)‖ ≤ C_phys` on `‖ξ‖ ≤ r_phys`, and (iv) exact `D^{-1 + δ + o(1)}` raw
   sensitivity together with growing-head dependent-family whitened decorrelation at any eventual
   sequence `‖ξ_i‖ ≤ r_phys`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1600000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsOp s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h →L[ℝ] HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h →L[ℝ] HsOp s h) := ⟨rfl⟩
private abbrev instContinuousENormHsOp2 {s h : ℕ} :
    ContinuousENorm (HsHead s h →L[ℝ] HsOp s h) :=
  @SeminormedAddGroup.toContinuousENorm (HsHead s h →L[ℝ] HsOp s h) _
attribute [local instance] instContinuousENormHsOp2

/-! ### Section 1: Wall-Domain Regularity of `orthoQHermite` and Separated Expansion of `nativeGKernel` -/

section WallDomainRegularity

/-- Clamping helper onto `[-r, r]`. -/
def clampInterval (r x : ℝ) : ℝ := max (-r) (min r x)

theorem clampInterval_mem {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    clampInterval r x ∈ Set.Icc (-r) r := by
  unfold clampInterval
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampInterval_of_mem {r x : ℝ} (hx : x ∈ Set.Icc (-r) r) :
    clampInterval r x = x := by
  unfold clampInterval
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem clampInterval_abs_sub_le (r x y : ℝ) :
    |clampInterval r x - clampInterval r y| ≤ |x - y| := by
  unfold clampInterval
  have h1 : |max (-r) (min r x) - max (-r) (min r y)| ≤ |min r x - min r y| := by
    rw [abs_le]
    rcases le_total (-r) (min r x) with hx | hx <;> rcases le_total (-r) (min r y) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]; exact abs_le.mp le_rfl
    · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith [le_abs_self (min r x - min r y), neg_le_abs (min r x - min r y)]
    · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith [le_abs_self (min r x - min r y), neg_le_abs (min r x - min r y)]
    · rw [max_eq_left hx, max_eq_left hy, _root_.sub_self]; constructor <;> linarith [abs_nonneg (min r x - min r y)]
  have h2 : |min r x - min r y| ≤ |x - y| := by
    rw [abs_le]
    rcases le_total r x with hx | hx <;> rcases le_total r y with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, _root_.sub_self]; constructor <;> linarith [abs_nonneg (x - y)]
    · rw [min_eq_left hx, min_eq_right hy]; constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_right hx, min_eq_left hy]; constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_right hx, min_eq_right hy]; exact abs_le.mp le_rfl
  exact h1.trans h2

/-- `Real.arccos` is invariant under clamping onto `[-1, 1]`. -/
theorem arccos_eq_arccos_clamp (y : ℝ) : Real.arccos y = Real.arccos (clampInterval 1 y) := by
  unfold clampInterval
  by_cases h1 : y ≤ -1
  · have hmin : min 1 y = y := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1, Real.arccos_eq_pi.mpr h1, Real.arccos_neg_one]
  · by_cases h2 : 1 ≤ y
    · have hmin : min 1 y = 1 := min_eq_left h2
      rw [hmin, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), Real.arccos_eq_zero.mpr h2, Real.arccos_one]
    · push_neg at h1 h2
      rw [min_eq_right h2.le, max_eq_right h1.le]

/-- `mehlerLift lam` is invariant under clamping onto `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
theorem mehlerLift_eq_clamp {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    mehlerLift lam x = mehlerLift lam (clampInterval (bohrRawRadius lam) x) := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  unfold mehlerLift
  congr 2
  have hdiv : clampInterval (bohrRawRadius lam) x / bohrRawRadius lam =
      clampInterval 1 (x / bohrRawRadius lam) := by
    unfold clampInterval
    have hmin : min (bohrRawRadius lam) x / bohrRawRadius lam = min 1 (x / bohrRawRadius lam) := by
      rcases le_total (bohrRawRadius lam) x with h | h
      · rw [min_eq_left h, div_self ha.ne', min_eq_left ((one_le_div ha).mpr h)]
      · rw [min_eq_right h, min_eq_right ((div_le_one ha).mpr h)]
    rcases le_total (-bohrRawRadius lam) (min (bohrRawRadius lam) x) with h | h
    · rw [max_eq_right h, hmin, max_eq_right]
      rw [← hmin, le_div_iff₀ ha]; linarith
    · rw [max_eq_left h, neg_div, div_self ha.ne', max_eq_left]
      rw [← hmin, div_le_iff₀ ha]; linarith
  rw [hdiv, ← arccos_eq_arccos_clamp]

/-- `orthoQHermite lam n` is invariant under clamping onto `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
theorem orthoQHermite_eq_clamp {lam : ℝ} (hl : 0 < lam) (n : ℕ) (x : ℝ) :
    orthoQHermite lam n x = orthoQHermite lam n (clampInterval (bohrRawRadius lam) x) := by
  unfold orthoQHermite realHermite
  rw [mehlerLift_eq_clamp hl x]

/-- Global uniform bound on `orthoQHermite lam n x` for ALL `x : ℝ` (zero exponential wall growth). -/
theorem orthoQHermite_abs_le_all {lam : ℝ} (hl : 0 < lam) (n : ℕ) (x : ℝ) :
    |orthoQHermite lam n x| ≤ qHermiteConst lam * ((n : ℝ) + 1) := by
  rw [orthoQHermite_eq_clamp hl n x]
  exact orthoQHermite_abs_le hl n (clampInterval_mem (bohr_raw_radius_lt_wall hl).1.le x)

/-- Global spatial Lipschitz bound on `orthoQHermite lam n` for ALL `x₁, x₂ : ℝ`. -/
theorem orthoQHermite_lipschitz_all {lam : ℝ} (hl : 0 < lam) (n : ℕ) (x₁ x₂ : ℝ) :
    |orthoQHermite lam n x₁ - orthoQHermite lam n x₂| ≤
      ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |x₁ - x₂| := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hP : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  rw [orthoQHermite_eq_clamp hl n x₁, orthoQHermite_eq_clamp hl n x₂]
  refine (orthoQHermite_lipschitz hl n (clampInterval_mem ha.le x₁) (clampInterval_mem ha.le x₂)).trans ?_
  exact mul_le_mul_of_nonneg_left (clampInterval_abs_sub_le _ x₁ x₂) (by positivity)

/-- Global continuity of `orthoQHermite lam n` on `ℝ`. -/
theorem continuous_orthoQHermite {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    Continuous (orthoQHermite lam n) := by
  have hlip := orthoQHermite_lipschitz_all hl n
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  let K : ℝ := ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ + 1
  have hK : 0 < K := by
    have ha := (bohr_raw_radius_lt_wall hl).1
    have hP := (canonical_heat_pochhammer_range lam hl).1
    dsimp only [K]; positivity
  refine ⟨ε / K, div_pos hε hK, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |orthoQHermite lam n y - orthoQHermite lam n x|
      ≤ ((n : ℝ) + 1) ^ 3 * (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹ * |y - x| := hlip y x
    _ ≤ K * |y - x| := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hy hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Strict inequality `1 + t^2 / 2 < Real.cosh t` for every `t > 0`. -/
theorem one_add_sq_div_two_lt_cosh {t : ℝ} (ht : 0 < t) :
    1 + t ^ 2 / 2 < Real.cosh t := by
  have hsinh : ∀ u : ℝ, 0 < u → u < Real.sinh u := fun u hu => by
    let g (x : ℝ) : ℝ := Real.sinh x - x
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (Real.cosh x - 1) x := fun x _ =>
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hpos : ∀ x ∈ Set.Ioo (0 : ℝ) u, 0 < Real.cosh x - 1 := fun x hx => by
      have h1 : (1 : ℝ) < Real.cosh x := by
        rw [Real.cosh_eq]
        have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx.1
        have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
        rw [hinv]
        have hsq : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_pos (by linarith)
        have hep : 0 < Real.exp x := Real.exp_pos x
        have : 2 * Real.exp x < Real.exp x * Real.exp x + 1 := by nlinarith
        have hmul : 2 < Real.exp x + (Real.exp x)⁻¹ := by
          have := (div_lt_div_iff_of_pos_right hep).mpr this
          rw [mul_div_cancel_right₀ _ hep.ne', add_div, mul_div_cancel_right₀ _ hep.ne', one_div] at this
          exact this
        linarith
      linarith
    have hstrict := strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [(hderiv x (interior_subset hx)).deriv]; exact hpos x (by simpa [interior_Icc] using hx))
    have hlt := hstrict (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
    dsimp only [g] at hlt; linarith
  let f (x : ℝ) : ℝ := Real.cosh x - (1 + x ^ 2 / 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (Real.sinh x - x) x := fun x _ => by
    have h1 := (Real.hasDerivAt_cosh x).sub
      ((hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_pow 2 x).div_const 2)))
    refine h1.congr_deriv ?_; ring
  have hstrict := strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [(hderiv x (interior_subset hx)).deriv]
      have hx' : 0 < x := (by simpa [interior_Icc] using hx : x ∈ Set.Ioo 0 t).1
      linarith [hsinh x hx'])
  have hlt := hstrict (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
  simp only [f, Real.cosh_zero] at hlt; linarith

/-- The raw wall factor lies strictly inside `cosh (lam / 4)` for every `lam > 0`. -/
theorem bohrRawWallFactor_lt_cosh {lam : ℝ} (hl : 0 < lam) :
    bohrRawWallFactor (canonicalHeatQ lam) < Real.cosh (lam / 4) := by
  unfold bohrRawWallFactor
  have hlog : -Real.log (canonicalHeatQ lam) = lam := by
    unfold canonicalHeatQ; rw [Real.log_exp]; ring
  dsimp only
  rw [hlog]
  have hle : 1 + min ((Real.cosh (lam / 2) - 1) / 4) (lam ^ 2 / 32) ≤ 1 + (lam / 4) ^ 2 / 2 := by
    have h1 : min ((Real.cosh (lam / 2) - 1) / 4) (lam ^ 2 / 32) ≤ lam ^ 2 / 32 := min_le_right _ _
    linarith [show (lam / 4) ^ 2 / 2 = lam ^ 2 / 32 by ring]
  exact hle.trans_lt (one_add_sq_div_two_lt_cosh (by positivity))

/-- Strict wall collar radius `r_w = exp (arcosh (bohrRawWallFactor q)) < chebR lam`. -/
def wallChebR (lam : ℝ) : ℝ :=
  Real.exp (Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam)))

theorem wallChebR_ge_one (lam : ℝ) : 1 ≤ wallChebR lam := by
  unfold wallChebR
  exact Real.one_le_exp (Real.arcosh_nonneg (bohr_raw_wall_factor_ge_one _))

theorem wallChebR_lt_chebR {lam : ℝ} (hl : 0 < lam) : wallChebR lam < chebR lam := by
  unfold wallChebR chebR canonicalHeatQ
  have hpow : Real.exp (-lam) ^ (-(1 / 4 : ℝ)) = Real.exp (lam / 4) := by
    rw [← Real.exp_mul]; ring_nf
  rw [hpow, Real.exp_lt_exp]
  have hL : 1 ≤ bohrRawWallFactor (canonicalHeatQ lam) := bohr_raw_wall_factor_ge_one _
  have hlt := bohrRawWallFactor_lt_cosh hl
  have h1 : Real.cosh (Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam))) < Real.cosh (lam / 4) := by
    rwa [Real.cosh_arcosh hL]
  by_contra hge; push_neg at hge
  have hmono : Real.cosh (lam / 4) ≤ Real.cosh (Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam))) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (Real.arcosh_nonneg hL)]
    exact hge
  linarith

/-- Joukowsky parametrization of any real `u` with `|u| ≤ cosh a_w`:
there exists `z : ℂ` with `z ≠ 0`, `‖z‖ ≤ exp a_w`, `‖z⁻¹‖ ≤ exp a_w`, and `(z + z⁻¹) / 2 = u`. -/
theorem joukowsky_param {a u : ℝ} (ha : 0 ≤ a) (hu : |u| ≤ Real.cosh a) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ Real.exp a ∧ ‖z⁻¹‖ ≤ Real.exp a ∧ (z + z⁻¹) / 2 = (u : ℂ) := by
  have he_ge1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  by_cases h1 : |u| ≤ 1
  · let θ := Real.arccos u
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hcos : Real.cos θ = u := Real.cos_arccos (abs_le.mp h1).1 (abs_le.mp h1).2
    refine ⟨z, Complex.exp_ne_zero _, ?_, ?_, ?_⟩
    · dsimp only [z]; rw [Complex.norm_exp_ofReal_mul_I]; exact he_ge1
    · dsimp only [z]; rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]; exact he_ge1
    · dsimp only [z]; rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
        Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, hcos]
      push_cast; ring
  · have hgt : 1 ≤ |u| := le_of_lt (not_le.mp h1)
    let t := Real.arcosh |u|
    have ht_nn : 0 ≤ t := Real.arcosh_nonneg hgt
    have ht_le : t ≤ a := by
      by_contra hlt; push_neg at hlt
      have hmono : Real.cosh a < Real.cosh t := by
        rw [Real.cosh_lt_cosh, abs_of_nonneg ha, abs_of_nonneg ht_nn]; exact hlt
      rw [Real.cosh_arcosh hgt] at hmono; linarith
    have het_le : Real.exp t ≤ Real.exp a := Real.exp_le_exp.mpr ht_le
    have het_inv : Real.exp (-t) ≤ Real.exp a := (Real.exp_le_exp.mpr (by linarith)).trans het_le
    rcases le_or_gt 0 u with hu0 | hu0
    · let z : ℂ := (Real.exp t : ℂ)
      refine ⟨z, Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne', ?_, ?_, ?_⟩
      · dsimp only [z]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]; exact het_le
      · dsimp only [z]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
          ← Real.exp_neg]; exact het_inv
      · dsimp only [z]; rw [← Complex.ofReal_inv, ← Real.exp_neg, ← Complex.ofReal_add,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Real.cosh_eq, Real.cosh_arcosh hgt,
          abs_of_nonneg hu0]
    · let z : ℂ := ((-Real.exp t : ℝ) : ℂ)
      refine ⟨z, Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (Real.exp_pos t).ne'), ?_, ?_, ?_⟩
      · dsimp only [z]; rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (Real.exp_pos t).le]; exact het_le
      · dsimp only [z]; rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (Real.exp_pos t).le, ← Real.exp_neg]; exact het_inv
      · dsimp only [z]; rw [← Complex.ofReal_inv, inv_neg, ← Real.exp_neg, ← Complex.ofReal_add,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
        have hceq : (-Real.exp t + -Real.exp (-t)) / 2 = -Real.cosh t := by rw [Real.cosh_eq]; ring
        rw [hceq, Real.cosh_arcosh hgt, abs_of_neg hu0, neg_neg]

/-- Exact Chebyshev evaluation on Joukowsky coordinates: `T_n((z + z⁻¹)/2) = (z^n + z^{-n})/2`. -/
theorem chebT_joukowsky (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ((T ℂ (n : ℤ)).eval ((z + z⁻¹) / 2)) = (z ^ n + (z⁻¹) ^ n) / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [T_zero]
    | 1 => simp [T_one]
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hrec : T ℂ (((m + 2 : ℕ) : ℤ)) = 2 * Polynomial.X * T ℂ (((m + 1 : ℕ) : ℤ)) - T ℂ (m : ℤ) := by
        simpa [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega,
          show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega] using T_add_two ℂ (m : ℤ)
      rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, hm1, hm0]
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      have hpow1 : z * (z⁻¹) ^ (m + 1) = (z⁻¹) ^ m := by
        rw [pow_succ', ← mul_assoc, hzz, one_mul]
      have hpow2 : z⁻¹ * z ^ (m + 1) = z ^ m := by
        rw [pow_succ', ← mul_assoc, mul_comm z⁻¹, hzz, one_mul]
      calc 2 * ((z + z⁻¹) / 2) * ((z ^ (m + 1) + (z⁻¹) ^ (m + 1)) / 2) - (z ^ m + (z⁻¹) ^ m) / 2
          = (z * z ^ (m + 1) + z * (z⁻¹) ^ (m + 1) + z⁻¹ * z ^ (m + 1) + z⁻¹ * (z⁻¹) ^ (m + 1) -
              z ^ m - (z⁻¹) ^ m) / 2 := by ring
        _ = (z ^ (m + 2) + (z⁻¹) ^ (m + 2)) / 2 := by
            rw [hpow1, hpow2, ← pow_succ', ← pow_succ']; ring

/-- Exact second-kind Chebyshev evaluation on Joukowsky coordinates:
`U_m((z + z⁻¹)/2) = ∑_{j=0}^m z^{m - j} * (z⁻¹)^j`. -/
theorem chebU_joukowsky (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ((U ℂ (m : ℤ)).eval ((z + z⁻¹) / 2)) = ∑ j ∈ Finset.range (m + 1), z ^ (m - j) * (z⁻¹) ^ j := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [U_zero]
    | 1 => simp [U_one, Finset.sum_range_succ]; ring
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hrec : U ℂ (((k + 2 : ℕ) : ℤ)) = 2 * Polynomial.X * U ℂ (((k + 1 : ℕ) : ℤ)) - U ℂ (k : ℤ) := by
        simpa [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
          show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega] using U_add_two ℂ (k : ℤ)
      rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, hk1, hk0]
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      have hmul1 : z * ∑ j ∈ Finset.range (k + 2), z ^ (k + 1 - j) * (z⁻¹) ^ j =
          z ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), z ^ (k + 1 - j) * (z⁻¹) ^ (j + 1) := by
        rw [Finset.mul_sum, Finset.sum_range_succ']
        have h0 : z * (z ^ (k + 1 - 0) * (z⁻¹) ^ 0) = z ^ (k + 2) := by
          simp [pow_succ']
        rw [h0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        have hsub : k + 1 - (j + 1) = k - j := by omega
        have hsub2 : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, hsub2, pow_succ' z (k - j)]; ring
      have hmul2 : z⁻¹ * ∑ j ∈ Finset.range (k + 2), z ^ (k + 1 - j) * (z⁻¹) ^ j =
          (∑ j ∈ Finset.range (k + 1), z ^ (k - j) * (z⁻¹) ^ j) + (z⁻¹) ^ (k + 2) := by
        rw [Finset.mul_sum, Finset.sum_range_succ]
        have hlast : z⁻¹ * (z ^ (k + 1 - (k + 1)) * (z⁻¹) ^ (k + 1)) = (z⁻¹) ^ (k + 2) := by
          simp [pow_succ']
        rw [hlast]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, pow_succ', ← mul_assoc, ← mul_assoc, mul_comm z⁻¹ z, hzz, one_mul]
      have hrhs : ∑ j ∈ Finset.range (k + 3), z ^ (k + 2 - j) * (z⁻¹) ^ j =
          z ^ (k + 2) + (∑ j ∈ Finset.range (k + 1), z ^ (k + 1 - j) * (z⁻¹) ^ (j + 1)) + (z⁻¹) ^ (k + 2) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have h0 : z ^ (k + 2 - 0) * (z⁻¹) ^ 0 = z ^ (k + 2) := by simp
        have hlast : z ^ (k + 2 - (k + 2)) * (z⁻¹) ^ (k + 2) = (z⁻¹) ^ (k + 2) := by simp
        rw [h0, hlast]
        have hmid : (∑ j ∈ Finset.range (k + 1), z ^ (k + 2 - (j + 1)) * (z⁻¹) ^ (j + 1)) =
            ∑ j ∈ Finset.range (k + 1), z ^ (k + 1 - j) * (z⁻¹) ^ (j + 1) :=
          Finset.sum_congr rfl fun j _ => by congr 2; omega
        rw [hmid]; ring
      rw [hrhs]
      have hsimp : 2 * ((z + z⁻¹) / 2) * (∑ j ∈ Finset.range (k + 2), z ^ (k + 1 - j) * (z⁻¹) ^ j) =
          (z * ∑ j ∈ Finset.range (k + 2), z ^ (k + 1 - j) * (z⁻¹) ^ j) +
          (z⁻¹ * ∑ j ∈ Finset.range (k + 2), z ^ (k + 1 - j) * (z⁻¹) ^ j) := by ring
      rw [hsimp, hmul1, hmul2]; ring

/-- Uniform bound and Lipschitz bound for `T_n` on `[-cosh a, cosh a]`. -/
theorem chebT_cosh_bound_and_lipschitz (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∀ u : ℝ, |u| ≤ Real.cosh a → |(T ℝ (n : ℤ)).eval u| ≤ Real.exp a ^ n) ∧
    (∀ u₁ u₂ : ℝ, |u₁| ≤ Real.cosh a → |u₂| ≤ Real.cosh a →
      |(T ℝ (n : ℤ)).eval u₁ - (T ℝ (n : ℤ)).eval u₂| ≤ (n : ℝ) ^ 2 * Real.exp a ^ n * |u₁ - u₂|) := by
  have he1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have hT_bd : ∀ u : ℝ, |u| ≤ Real.cosh a → |(T ℝ (n : ℤ)).eval u| ≤ Real.exp a ^ n := fun u hu => by
    obtain ⟨z, hz, hz1, hz2, hzu⟩ := joukowsky_param ha hu
    have hmap : (((T ℝ (n : ℤ)).eval u : ℝ) : ℂ) = (T ℂ (n : ℤ)).eval (u : ℂ) := by
      simpa using (Polynomial.eval_map_apply (Complex.ofRealHom) (u : ℂ) (p := T ℝ (n : ℤ))).symm.trans
        (by rw [Polynomial.Chebyshev.map_T])
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hmap, ← hzu, chebT_joukowsky n hz]
    calc ‖(z ^ n + (z⁻¹) ^ n) / 2‖ = ‖z ^ n + (z⁻¹) ^ n‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖z‖ ^ n + ‖z⁻¹‖ ^ n) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_pow, norm_pow])
      _ ≤ (Real.exp a ^ n + Real.exp a ^ n) / 2 := by
          gcongr
      _ = Real.exp a ^ n := by ring
  refine ⟨hT_bd, fun u₁ u₂ hu₁ hu₂ => ?_⟩
  cases n with
  | zero => simp [T_zero]
  | succ m =>
    have hU_bd : ∀ u : ℝ, |u| ≤ Real.cosh a → |(U ℝ (m : ℤ)).eval u| ≤ ((m : ℝ) + 1) * Real.exp a ^ m := fun u hu => by
      obtain ⟨z, hz, hz1, hz2, hzu⟩ := joukowsky_param ha hu
      have hmap : (((U ℝ (m : ℤ)).eval u : ℝ) : ℂ) = (U ℂ (m : ℤ)).eval (u : ℂ) := by
        simpa using (Polynomial.eval_map_apply (Complex.ofRealHom) (u : ℂ) (p := U ℝ (m : ℤ))).symm.trans
          (by rw [Polynomial.Chebyshev.map_U])
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hmap, ← hzu, chebU_joukowsky m hz]
      calc ‖∑ j ∈ Finset.range (m + 1), z ^ (m - j) * (z⁻¹) ^ j‖
          ≤ ∑ j ∈ Finset.range (m + 1), ‖z ^ (m - j) * (z⁻¹) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1), Real.exp a ^ m := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖z‖ ^ (m - j) * ‖z⁻¹‖ ^ j ≤ Real.exp a ^ (m - j) * Real.exp a ^ j :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz1 _) (pow_le_pow_left₀ (norm_nonneg _) hz2 _)
                    (by positivity) (by positivity)
              _ = Real.exp a ^ m := by rw [← pow_add, Nat.sub_add_cancel hlt]
        _ = ((m : ℝ) + 1) * Real.exp a ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
    have hderiv_le : ∀ u ∈ Set.Icc (-Real.cosh a) (Real.cosh a),
        ‖deriv (fun x => (T ℝ (((m + 1 : ℕ) : ℤ))).eval x) u‖ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp a ^ (m + 1) := fun u hu => by
      have hhd : HasDerivAt (fun x => (T ℝ (((m + 1 : ℕ) : ℤ))).eval x)
          ((Polynomial.derivative (T ℝ (((m + 1 : ℕ) : ℤ)))).eval u) u := Polynomial.hasDerivAt _ u
      rw [hhd.deriv, Polynomial.Chebyshev.T_derivative_eq_U]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_intCast, Polynomial.eval_natCast, Polynomial.eval_one,
        Int.cast_add, Int.cast_natCast, Int.cast_one,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      have hU := hU_bd u (abs_le.mpr hu)
      have hpow : Real.exp a ^ m ≤ Real.exp a ^ (m + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) he1
      calc ((m : ℝ) + 1) * |(U ℝ (m : ℤ)).eval u|
          ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * Real.exp a ^ m) := mul_le_mul_of_nonneg_left hU (by positivity)
        _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * Real.exp a ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
        _ = ((m : ℝ) + 1) ^ 2 * Real.exp a ^ (m + 1) := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x => (T ℝ (((m + 1 : ℕ) : ℤ))).eval x)
      (fun x _ => (Polynomial.hasDerivAt _ x).differentiableAt) hderiv_le (convex_Icc _ _)
      (abs_le.mp hu₂) (abs_le.mp hu₁)
    simpa only [Real.norm_eq_abs] using hmvt

/-- Exact complex 4-factor identity for `bohrMehlerDenomFactor` in Joukowsky coordinates. -/
theorem bohrMehlerDenomFactor_joukowsky (u : ℝ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    {x y : ℝ} (hx : (z + z⁻¹) / 2 = (x : ℂ)) (hy : (w + w⁻¹) / 2 = (y : ℂ)) :
    ((bohrMehlerDenomFactor u x y : ℝ) : ℂ) =
      (1 - (u : ℂ) * z * w) * (1 - (u : ℂ) * z * w⁻¹) *
        (1 - (u : ℂ) * z⁻¹ * w) * (1 - (u : ℂ) * z⁻¹ * w⁻¹) := by
  unfold bohrMehlerDenomFactor
  push_cast
  rw [← hx, ← hy]
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have hz2 : (z + z⁻¹) ^ 2 = z ^ 2 + (z⁻¹) ^ 2 + 2 := by linear_combination 2 * hzz
  have hw2 : (w + w⁻¹) ^ 2 = w ^ 2 + (w⁻¹) ^ 2 + 2 := by linear_combination 2 * hww
  have h1 : (1 - (u : ℂ) * z * w) * (1 - (u : ℂ) * z⁻¹ * w⁻¹) =
      1 - (u : ℂ) * (z * w + z⁻¹ * w⁻¹) + (u : ℂ) ^ 2 := by
    calc (1 - (u : ℂ) * z * w) * (1 - (u : ℂ) * z⁻¹ * w⁻¹)
        = 1 - (u : ℂ) * (z * w + z⁻¹ * w⁻¹) + (u : ℂ) ^ 2 * (z * z⁻¹) * (w * w⁻¹) := by ring
      _ = 1 - (u : ℂ) * (z * w + z⁻¹ * w⁻¹) + (u : ℂ) ^ 2 := by rw [hzz, hww]; ring
  have h2 : (1 - (u : ℂ) * z * w⁻¹) * (1 - (u : ℂ) * z⁻¹ * w) =
      1 - (u : ℂ) * (z * w⁻¹ + z⁻¹ * w) + (u : ℂ) ^ 2 := by
    calc (1 - (u : ℂ) * z * w⁻¹) * (1 - (u : ℂ) * z⁻¹ * w)
        = 1 - (u : ℂ) * (z * w⁻¹ + z⁻¹ * w) + (u : ℂ) ^ 2 * (z * z⁻¹) * (w * w⁻¹) := by ring
      _ = 1 - (u : ℂ) * (z * w⁻¹ + z⁻¹ * w) + (u : ℂ) ^ 2 := by rw [hzz, hww]; ring
  have hprod : (z * w + z⁻¹ * w⁻¹) * (z * w⁻¹ + z⁻¹ * w) = z ^ 2 + (z⁻¹) ^ 2 + w ^ 2 + (w⁻¹) ^ 2 := by
    calc (z * w + z⁻¹ * w⁻¹) * (z * w⁻¹ + z⁻¹ * w)
        = z ^ 2 * (w * w⁻¹) + (z⁻¹) ^ 2 * (w * w⁻¹) + w ^ 2 * (z * z⁻¹) + (w⁻¹) ^ 2 * (z * z⁻¹) := by ring
      _ = z ^ 2 + (z⁻¹) ^ 2 + w ^ 2 + (w⁻¹) ^ 2 := by rw [hzz, hww]; ring
  have h3 : (1 - (u : ℂ) * z * w) * (1 - (u : ℂ) * z * w⁻¹) *
        (1 - (u : ℂ) * z⁻¹ * w) * (1 - (u : ℂ) * z⁻¹ * w⁻¹) =
      ((1 - (u : ℂ) * z * w) * (1 - (u : ℂ) * z⁻¹ * w⁻¹)) *
      ((1 - (u : ℂ) * z * w⁻¹) * (1 - (u : ℂ) * z⁻¹ * w)) := by ring
  rw [h3, h1, h2]
  have hsum : (z * w + z⁻¹ * w⁻¹) + (z * w⁻¹ + z⁻¹ * w) = (z + z⁻¹) * (w + w⁻¹) := by ring
  have hquad : (z + z⁻¹) ^ 2 + (w + w⁻¹) ^ 2 = (z * w + z⁻¹ * w⁻¹) * (z * w⁻¹ + z⁻¹ * w) + 4 := by
    rw [hz2, hw2, hprod]; ring
  calc (1 - (u : ℂ) ^ 2) ^ 2 - 4 * (u : ℂ) * (1 + (u : ℂ) ^ 2) * ((z + z⁻¹) / 2) * ((w + w⁻¹) / 2) +
        4 * (u : ℂ) ^ 2 * (((z + z⁻¹) / 2) ^ 2 + ((w + w⁻¹) / 2) ^ 2)
      = (1 - (u : ℂ) ^ 2) ^ 2 - (u : ℂ) * (1 + (u : ℂ) ^ 2) * ((z + z⁻¹) * (w + w⁻¹)) +
        (u : ℂ) ^ 2 * ((z + z⁻¹) ^ 2 + (w + w⁻¹) ^ 2) := by ring
    _ = (1 - (u : ℂ) ^ 2) ^ 2 - (u : ℂ) * (1 + (u : ℂ) ^ 2) * ((z * w + z⁻¹ * w⁻¹) + (z * w⁻¹ + z⁻¹ * w)) +
        (u : ℂ) ^ 2 * ((z * w + z⁻¹ * w⁻¹) * (z * w⁻¹ + z⁻¹ * w) + 4) := by rw [← hsum, hquad]
    _ = (1 - (u : ℂ) * (z * w + z⁻¹ * w⁻¹) + (u : ℂ) ^ 2) *
        (1 - (u : ℂ) * (z * w⁻¹ + z⁻¹ * w) + (u : ℂ) ^ 2) := by ring

/-- Exact log-Chebyshev expansion of `bohrMehlerDenomFactor u x y` on `|x|, |y| ≤ cosh a` whenever
`0 ≤ u` and `u * (exp a)^2 < 1`. -/
theorem bohr_mehler_denom_factor_wall_log_series {u a x y : ℝ}
    (hu0 : 0 ≤ u) (ha : 0 ≤ a) (hua : u * Real.exp a ^ 2 < 1)
    (hx : |x| ≤ Real.cosh a) (hy : |y| ≤ Real.cosh a) :
    0 < bohrMehlerDenomFactor u x y ∧
    HasSum (fun k : ℕ => 4 * (u ^ (k + 1) / ((k : ℝ) + 1)) *
        (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y)
      (-Real.log (bohrMehlerDenomFactor u x y)) := by
  obtain ⟨z, hz, hz1, hz2, hzx⟩ := joukowsky_param ha hx
  obtain ⟨w, hw, hw1, hw2, hwy⟩ := joukowsky_param ha hy
  have hnorm_lt : ∀ ζ : ℂ, ‖ζ‖ ≤ Real.exp a ^ 2 → ‖(u : ℂ) * ζ‖ < 1 := fun ζ hζ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left hζ hu0).trans_lt hua
  have hzw1 : ‖(u : ℂ) * (z * w)‖ < 1 := hnorm_lt _ (by rw [norm_mul, sq]; exact mul_le_mul hz1 hw1 (norm_nonneg _) (by positivity))
  have hzw2 : ‖(u : ℂ) * (z * w⁻¹)‖ < 1 := hnorm_lt _ (by rw [norm_mul, sq]; exact mul_le_mul hz1 hw2 (norm_nonneg _) (by positivity))
  have hzw3 : ‖(u : ℂ) * (z⁻¹ * w)‖ < 1 := hnorm_lt _ (by rw [norm_mul, sq]; exact mul_le_mul hz2 hw1 (norm_nonneg _) (by positivity))
  have hzw4 : ‖(u : ℂ) * (z⁻¹ * w⁻¹)‖ < 1 := hnorm_lt _ (by rw [norm_mul, sq]; exact mul_le_mul hz2 hw2 (norm_nonneg _) (by positivity))
  have hshift : ∀ ξ : ℂ, ‖ξ‖ < 1 →
      HasSum (fun k : ℕ => ξ ^ (k + 1) / (((k + 1 : ℕ) : ℂ))) (-Complex.log (1 - ξ)) := fun ξ hξ => by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => ξ ^ n / (n : ℂ)) 1).mpr
      (Complex.hasSum_taylorSeries_neg_log hξ)
    simpa only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] using h
  have hs1 := hshift _ hzw1
  have hs2 := hshift _ hzw2
  have hs3 := hshift _ hzw3
  have hs4 := hshift _ hzw4
  have hsumC : HasSum (fun k : ℕ =>
        ((4 * (u ^ (k + 1) / ((k : ℝ) + 1)) *
          (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y : ℝ) : ℂ))
      (-(Complex.log (1 - (u : ℂ) * (z * w)) + Complex.log (1 - (u : ℂ) * (z * w⁻¹)) +
         Complex.log (1 - (u : ℂ) * (z⁻¹ * w)) + Complex.log (1 - (u : ℂ) * (z⁻¹ * w⁻¹)))) := by
    have hadd := ((hs1.add hs2).add hs3).add hs4
    have hlim : -Complex.log (1 - (u : ℂ) * (z * w)) + -Complex.log (1 - (u : ℂ) * (z * w⁻¹)) +
        -Complex.log (1 - (u : ℂ) * (z⁻¹ * w)) + -Complex.log (1 - (u : ℂ) * (z⁻¹ * w⁻¹)) =
        -(Complex.log (1 - (u : ℂ) * (z * w)) + Complex.log (1 - (u : ℂ) * (z * w⁻¹)) +
          Complex.log (1 - (u : ℂ) * (z⁻¹ * w)) + Complex.log (1 - (u : ℂ) * (z⁻¹ * w⁻¹))) := by ring
    rw [hlim] at hadd
    refine hadd.congr_fun fun k => ?_
    have hTx : (((T ℝ ((k : ℤ) + 1)).eval x : ℝ) : ℂ) = (z ^ (k + 1) + (z⁻¹) ^ (k + 1)) / 2 := by
      have hm : (((T ℝ (((k + 1 : ℕ) : ℤ))).eval x : ℝ) : ℂ) = (T ℂ (((k + 1 : ℕ) : ℤ))).eval (x : ℂ) := by
        simpa using (Polynomial.eval_map_apply Complex.ofRealHom (x : ℂ) (p := T ℝ (((k + 1 : ℕ) : ℤ)))).symm.trans
          (by rw [Polynomial.Chebyshev.map_T])
      simp only [Nat.cast_add, Nat.cast_one] at hm
      exact hm.trans (by rw [← hzx]; exact chebT_joukowsky (k + 1) hz)
    have hTy : (((T ℝ ((k : ℤ) + 1)).eval y : ℝ) : ℂ) = (w ^ (k + 1) + (w⁻¹) ^ (k + 1)) / 2 := by
      have hm : (((T ℝ (((k + 1 : ℕ) : ℤ))).eval y : ℝ) : ℂ) = (T ℂ (((k + 1 : ℕ) : ℤ))).eval (y : ℂ) := by
        simpa using (Polynomial.eval_map_apply Complex.ofRealHom (y : ℂ) (p := T ℝ (((k + 1 : ℕ) : ℤ)))).symm.trans
          (by rw [Polynomial.Chebyshev.map_T])
      simp only [Nat.cast_add, Nat.cast_one] at hm
      exact hm.trans (by rw [← hwy]; exact chebT_joukowsky (k + 1) hw)
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one]
    rw [hTx, hTy]
    simp only [mul_pow]; ring
  let S : ℝ := ∑' k : ℕ, 4 * (u ^ (k + 1) / ((k : ℝ) + 1)) *
      (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y
  have hsumR : HasSum (fun k : ℕ => 4 * (u ^ (k + 1) / ((k : ℝ) + 1)) *
        (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y) S := by
    have hre := Complex.reCLM.hasSum hsumC
    have hs : Summable (fun k : ℕ => 4 * (u ^ (k + 1) / ((k : ℝ) + 1)) *
        (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y) := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre.summable
    exact hs.hasSum
  have hSC : (S : ℂ) = -(Complex.log (1 - (u : ℂ) * (z * w)) + Complex.log (1 - (u : ℂ) * (z * w⁻¹)) +
      Complex.log (1 - (u : ℂ) * (z⁻¹ * w)) + Complex.log (1 - (u : ℂ) * (z⁻¹ * w⁻¹))) :=
    (Complex.ofRealCLM.hasSum hsumR).unique hsumC
  have hne : ∀ ξ : ℂ, ‖ξ‖ < 1 → (1 : ℂ) - ξ ≠ 0 := fun ξ hξ h0 => by
    have : ξ = 1 := (sub_eq_zero.mp h0).symm
    subst this; simp at hξ
  have hexpC : Complex.exp (S : ℂ) = ((bohrMehlerDenomFactor u x y : ℝ) : ℂ)⁻¹ := by
    rw [hSC, Complex.exp_neg, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_log (hne _ hzw1), Complex.exp_log (hne _ hzw2),
      Complex.exp_log (hne _ hzw3), Complex.exp_log (hne _ hzw4),
      bohrMehlerDenomFactor_joukowsky u hz hw hzx hwy]
    simp only [mul_assoc]
  have hexpR : Real.exp S = (bohrMehlerDenomFactor u x y)⁻¹ := by
    have h1 := congrArg Complex.re hexpC
    rw [← Complex.ofReal_exp, Complex.ofReal_re, ← Complex.ofReal_inv, Complex.ofReal_re] at h1
    exact h1
  have hpos : 0 < bohrMehlerDenomFactor u x y := by
    have hinv_pos : 0 < (bohrMehlerDenomFactor u x y)⁻¹ := hexpR ▸ Real.exp_pos S
    exact inv_pos.mp hinv_pos
  have hlog_eq : -Real.log (bohrMehlerDenomFactor u x y) = S := by
    rw [← Real.log_inv, ← hexpR, Real.log_exp]
  rw [hlog_eq]
  exact ⟨hpos, hsumR⟩

/-- Exact log-Chebyshev expansion of `bohrMehlerKernel lam x y` on the ENTIRE wall box
`[-wall lam, wall lam] × [-wall lam, wall lam]`. -/
theorem bohr_mehler_wall_log_series {lam x y : ℝ} (hl : 0 < lam)
    (hx : |x| ≤ wall lam) (hy : |y| ≤ wall lam) :
    0 < bohrMehlerKernel lam x y ∧
    HasSum (fun m : ℕ => bohrMehlerLogCoeff lam m *
        ((T ℝ ((m : ℤ) + 1)).eval (x / bohrRawRadius lam) *
          (T ℝ ((m : ℤ) + 1)).eval (y / bohrRawRadius lam) -
         (T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0))
      ((1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam x y / bohrMehlerKernel lam 0 0)) := by
  let q := canonicalHeatQ lam
  let r := q ^ 2
  let a := bohrRawRadius lam
  let aw := Real.arcosh (bohrRawWallFactor q)
  have ha_pos : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have haw_nn : 0 ≤ aw := Real.arcosh_nonneg (bohr_raw_wall_factor_ge_one q)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hcosh_eq : Real.cosh aw = bohrRawWallFactor q := Real.cosh_arcosh (bohr_raw_wall_factor_ge_one q)
  have hx' : |x / a| ≤ Real.cosh aw := by
    rw [hcosh_eq, abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos, mul_comm]; exact hx
  have hy' : |y / a| ≤ Real.cosh aw := by
    rw [hcosh_eq, abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos, mul_comm]; exact hy
  have h0' : |(0 : ℝ)| ≤ Real.cosh aw := by rw [abs_zero]; exact (zero_le_one.trans (Real.one_le_cosh aw))
  have hrw_lt : Real.exp aw < chebR lam := wallChebR_lt_chebR hl
  have hqrw_lt : r * Real.exp aw ^ 2 < 1 := by
    have hsq : Real.exp aw ^ 2 ≤ chebR lam ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hrw_lt.le 2
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg q)).trans_lt (q_sq_mul_chebR_sq_lt_one hl)
  have hstep : ∀ (u1 u2 : ℝ), |u1| ≤ Real.cosh aw → |u2| ≤ Real.cosh aw →
      (∀ j : ℕ, 0 < bohrMehlerDenomFactor (r * q ^ j) u1 u2) ∧
      Multipliable (fun j : ℕ => bohrMehlerDenomFactor (r * q ^ j) u1 u2) ∧
      0 < (∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) u1 u2) ∧
      HasSum (fun m : ℕ => 2 * bohrMehlerLogCoeff lam m *
          (T ℝ ((m : ℤ) + 1)).eval u1 * (T ℝ ((m : ℤ) + 1)).eval u2)
        (-Real.log (∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) u1 u2)) := fun u1 u2 hu1 hu2 => by
    have hqj_le1 : ∀ j : ℕ, q ^ j ≤ 1 := fun j => pow_le_one₀ hq0.le hq1.le
    have hfactor : ∀ j : ℕ, 0 < bohrMehlerDenomFactor (r * q ^ j) u1 u2 ∧
        HasSum (fun k : ℕ => 4 * ((r * q ^ j) ^ (k + 1) / ((k : ℝ) + 1)) *
            (T ℝ ((k : ℤ) + 1)).eval u1 * (T ℝ ((k : ℤ) + 1)).eval u2)
          (-Real.log (bohrMehlerDenomFactor (r * q ^ j) u1 u2)) := fun j =>
      bohr_mehler_denom_factor_wall_log_series (by positivity) haw_nn
        (by calc r * q ^ j * Real.exp aw ^ 2 = (r * Real.exp aw ^ 2) * q ^ j := by ring
              _ ≤ (r * Real.exp aw ^ 2) * 1 := mul_le_mul_of_nonneg_left (hqj_le1 j) (by positivity)
              _ < 1 := by linarith) hu1 hu2
    -- Double summability over `(j, k) : ℕ × ℕ`:
    let f (j k : ℕ) : ℝ := 4 * ((r * q ^ j) ^ (k + 1) / ((k : ℝ) + 1)) *
      (T ℝ ((k : ℤ) + 1)).eval u1 * (T ℝ ((k : ℤ) + 1)).eval u2
    have hmaj : Summable (fun p : ℕ × ℕ => 4 * (r * Real.exp aw ^ 2) ^ (p.2 + 1) * q ^ p.1) := by
      have h1 : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one hq0.le hq1
      have h2 : Summable (fun k : ℕ => 4 * (r * Real.exp aw ^ 2) ^ (k + 1)) :=
        ((summable_geometric_of_lt_one (by positivity) hqrw_lt).comp_injective Nat.succ_injective).mul_left 4
      exact (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).congr fun p => by ring
    have hf_le : ∀ j k : ℕ, ‖f j k‖ ≤ 4 * (r * Real.exp aw ^ 2) ^ (k + 1) * q ^ j := fun j k => by
      dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r * q ^ j) ^ (k + 1) / ((k : ℝ) + 1))]
      have hT1 := (chebT_cosh_bound_and_lipschitz (k + 1) haw_nn).1 u1 hu1
      have hT2 := (chebT_cosh_bound_and_lipschitz (k + 1) haw_nn).1 u2 hu2
      have hdiv : (r * q ^ j) ^ (k + 1) / ((k : ℝ) + 1) ≤ (r * q ^ j) ^ (k + 1) :=
        div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hqp : (q ^ j) ^ (k + 1) ≤ q ^ j := by
        rw [pow_succ]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (hqj_le1 j))
      calc 4 * ((r * q ^ j) ^ (k + 1) / ((k : ℝ) + 1)) *
            |(T ℝ ((k : ℤ) + 1)).eval u1| * |(T ℝ ((k : ℤ) + 1)).eval u2|
          ≤ 4 * (r * q ^ j) ^ (k + 1) * Real.exp aw ^ (k + 1) * Real.exp aw ^ (k + 1) := by
            have hT1' : |(T ℝ ((k : ℤ) + 1)).eval u1| ≤ Real.exp aw ^ (k + 1) := by simpa using hT1
            have hT2' : |(T ℝ ((k : ℤ) + 1)).eval u2| ≤ Real.exp aw ^ (k + 1) := by simpa using hT2
            gcongr
        _ = 4 * (r * Real.exp aw ^ 2) ^ (k + 1) * (q ^ j) ^ (k + 1) := by
            rw [mul_pow, mul_pow, ← pow_mul, two_mul, pow_add]; ring
        _ ≤ 4 * (r * Real.exp aw ^ 2) ^ (k + 1) * q ^ j :=
            mul_le_mul_of_nonneg_left hqp (by positivity)
    have hf_sum : Summable (fun p : ℕ × ℕ => f p.1 p.2) :=
      Summable.of_norm_bounded hmaj fun p => hf_le p.1 p.2
    have hlog_sum : Summable (fun j : ℕ => Real.log (bohrMehlerDenomFactor (r * q ^ j) u1 u2)) := by
      have hrow : ∀ j, HasSum (fun k => f j k) (-Real.log (bohrMehlerDenomFactor (r * q ^ j) u1 u2)) :=
        fun j => (hfactor j).2
      have h2_sum : Summable (fun k : ℕ => 4 * (r * Real.exp aw ^ 2) ^ (k + 1)) :=
        ((summable_geometric_of_lt_one (by positivity) hqrw_lt).comp_injective Nat.succ_injective).mul_left 4
      have hs_neg : Summable (fun j => -Real.log (bohrMehlerDenomFactor (r * q ^ j) u1 u2)) := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left (∑' k, 4 * (r * Real.exp aw ^ 2) ^ (k + 1))) fun j => ?_
        rw [← (hrow j).tsum_eq]
        calc ‖∑' k, f j k‖ ≤ ∑' k, ‖f j k‖ :=
              norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hf_le j) (h2_sum.mul_right (q ^ j)))
          _ ≤ ∑' k, 4 * (r * Real.exp aw ^ 2) ^ (k + 1) * q ^ j :=
              Summable.tsum_le_tsum (hf_le j) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hf_le j) (h2_sum.mul_right (q ^ j))) (h2_sum.mul_right (q ^ j))
          _ = (∑' k, 4 * (r * Real.exp aw ^ 2) ^ (k + 1)) * q ^ j := tsum_mul_right
      exact (hs_neg.neg).congr fun j => neg_neg _
    have hmult : HasProd (fun j => bohrMehlerDenomFactor (r * q ^ j) u1 u2)
        (Real.exp (∑' j, Real.log (bohrMehlerDenomFactor (r * q ^ j) u1 u2))) := by
      have h1 := hlog_sum.hasSum.rexp
      refine h1.congr_fun fun j => (Real.exp_log (hfactor j).1).symm
    have hprod_pos : 0 < ∏' j, bohrMehlerDenomFactor (r * q ^ j) u1 u2 := by
      rw [hmult.tprod_eq]; exact Real.exp_pos _
    have hlog_prod : -Real.log (∏' j, bohrMehlerDenomFactor (r * q ^ j) u1 u2) =
        ∑' j, -Real.log (bohrMehlerDenomFactor (r * q ^ j) u1 u2) := by
      rw [hmult.tprod_eq, Real.log_exp, tsum_neg]
    -- Swap `∑' j ∑' k` = `∑' k ∑' j`:
    have hcol : ∀ k : ℕ, HasSum (fun j => f j k)
        (2 * bohrMehlerLogCoeff lam k * (T ℝ ((k : ℤ) + 1)).eval u1 * (T ℝ ((k : ℤ) + 1)).eval u2) := fun k => by
      have hqk_lt : q ^ (k + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
      have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ q ^ (k + 1)) hqk_lt
      have hsc := hg.mul_left (4 * (r ^ (k + 1) / ((k : ℝ) + 1)) *
        (T ℝ ((k : ℤ) + 1)).eval u1 * (T ℝ ((k : ℤ) + 1)).eval u2)
      refine (hsc.congr_fun fun j => ?_).trans_eq ?_
      · dsimp only [f]
        rw [mul_pow, show (q ^ j) ^ (k + 1) = (q ^ (k + 1)) ^ j by rw [← pow_mul, mul_comm, pow_mul]]; ring
      · unfold bohrMehlerLogCoeff; dsimp only [r, q]; field_simp [(sub_pos.mpr hqk_lt).ne']; ring
    have htot_eq : -Real.log (∏' j, bohrMehlerDenomFactor (r * q ^ j) u1 u2) =
        ∑' k, 2 * bohrMehlerLogCoeff lam k * (T ℝ ((k : ℤ) + 1)).eval u1 * (T ℝ ((k : ℤ) + 1)).eval u2 := by
      rw [hlog_prod]
      have h1 : (∑' j, -Real.log (bohrMehlerDenomFactor (r * q ^ j) u1 u2)) = ∑' j, ∑' k, f j k :=
        tsum_congr fun j => ((hfactor j).2.tsum_eq).symm
      have hcomm := Summable.tsum_comm' (f := f) hf_sum (fun j => (hfactor j).2.summable) (fun k => (hcol k).summable)
      rw [h1, ← hcomm]
      exact tsum_congr fun k => (hcol k).tsum_eq
    have hsum_col : Summable (fun k : ℕ => 2 * bohrMehlerLogCoeff lam k *
        (T ℝ ((k : ℤ) + 1)).eval u1 * (T ℝ ((k : ℤ) + 1)).eval u2) := by
      have h1_sum : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one hq0.le hq1
      have h2_sum : Summable (fun k : ℕ => 4 * (r * Real.exp aw ^ 2) ^ (k + 1)) :=
        ((summable_geometric_of_lt_one (by positivity) hqrw_lt).comp_injective Nat.succ_injective).mul_left 4
      refine Summable.of_norm_bounded (h2_sum.mul_right (∑' j, q ^ j)) fun k => ?_
      rw [← (hcol k).tsum_eq]
      calc ‖∑' j, f j k‖ ≤ ∑' j, ‖f j k‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hf_le j k) (h1_sum.mul_left _))
        _ ≤ ∑' j, 4 * (r * Real.exp aw ^ 2) ^ (k + 1) * q ^ j :=
            Summable.tsum_le_tsum (fun j => hf_le j k) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hf_le j k) (h1_sum.mul_left _)) (h1_sum.mul_left _)
        _ = 4 * (r * Real.exp aw ^ 2) ^ (k + 1) * ∑' j, q ^ j := tsum_mul_left
    exact ⟨fun j => (hfactor j).1, hmult.multipliable, hprod_pos, htot_eq ▸ hsum_col.hasSum⟩
  have hxy := hstep (x / a) (y / a) hx' hy'
  have h00 := hstep 0 0 h0' h0'
  -- Numerator positivity: `0 < ∏' j, (1 - r^2 * q^j)`
  have hnum_pos : 0 < ∏' j : ℕ, (1 - r ^ 2 * q ^ j) := by
    have hK0_pos : 0 < bohrMehlerKernel lam 0 0 := bohr_mehler_kernel_pos hl (by simp) (by simp)
    unfold bohrMehlerKernel at hK0_pos; dsimp only at hK0_pos
    have hden0 : 0 < ∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) (0 / a) (0 / a) := by
      simpa only [zero_div] using h00.2.2.1
    exact (div_pos_iff_of_pos_right hden0).mp hK0_pos
  have hKxy_pos : 0 < bohrMehlerKernel lam x y := div_pos hnum_pos hxy.2.2.1
  have hK00_pos : 0 < bohrMehlerKernel lam 0 0 := bohr_mehler_kernel_pos hl (by simp) (by simp)
  refine ⟨hKxy_pos, ?_⟩
  have hratio_eq : bohrMehlerKernel lam x y / bohrMehlerKernel lam 0 0 =
      (∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) 0 0) /
      (∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) (x / a) (y / a)) := by
    unfold bohrMehlerKernel; dsimp only [a, r, q]; simp only [zero_div]
    have hnum_ne : (∏' j : ℕ, (1 - (canonicalHeatQ lam ^ 2) ^ 2 * canonicalHeatQ lam ^ j)) ≠ 0 := hnum_pos.ne'
    have hnum_ne' : (∏' j : ℕ, (1 - canonicalHeatQ lam ^ 4 * canonicalHeatQ lam ^ j)) ≠ 0 := by
      convert hnum_ne using 2; ext j; ring
    field_simp [hnum_ne', hxy.2.2.1.ne', h00.2.2.1.ne']
  have hlog_sub : (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam x y / bohrMehlerKernel lam 0 0) =
      (1 / 2 : ℝ) * (-Real.log (∏' j, bohrMehlerDenomFactor (r * q ^ j) (x / a) (y / a)) -
        (-Real.log (∏' j, bohrMehlerDenomFactor (r * q ^ j) 0 0))) := by
    rw [hratio_eq, Real.log_div h00.2.2.1.ne' hxy.2.2.1.ne']; ring
  have hsub := (hxy.2.2.2.sub h00.2.2.2).mul_left (1 / 2 : ℝ)
  rw [← hlog_sub] at hsub
  refine hsub.congr_fun fun m => by dsimp only [a]; ring

/-- Countable index type `WallIdx := Σ k : ℕ, Fin k → ℕ` for the separated wall expansion of `nativeGKernel`. -/
abbrev WallIdx := Σ k : ℕ, Fin k → ℕ

/-- Positive weight of the separated wall expansion of `nativeGKernel`. -/
def wallGCoeff {lam : ℝ} (_hl : 0 < lam) (p : WallIdx) : ℝ :=
  Real.sqrt (bohrMehlerKernel lam 0 0) *
    Real.exp (-(∑' m : ℕ, bohrMehlerLogCoeff lam m *
      ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0))) *
    ((p.1.factorial : ℝ)⁻¹ * ∏ i : Fin p.1, bohrMehlerLogCoeff lam (p.2 i))

/-- 1D Chebyshev product factor `u_p(x) = ∏_{i < k} T_{m_i + 1}(x / a)` for `p = ⟨k, m⟩`. -/
def wallGFun (lam : ℝ) (p : WallIdx) (x : ℝ) : ℝ :=
  ∏ i : Fin p.1, (T ℝ ((p.2 i : ℤ) + 1)).eval (x / bohrRawRadius lam)

/-- Explicit sup-norm envelope of `wallGFun lam p` on `[-wall lam, wall lam]`. -/
def wallGBd (lam : ℝ) (p : WallIdx) : ℝ :=
  ∏ i : Fin p.1, wallChebR lam ^ (p.2 i + 1)

/-- Explicit Lipschitz envelope of `wallGFun lam p` on `[-wall lam, wall lam]`. -/
def wallGLip (lam : ℝ) (p : WallIdx) : ℝ :=
  (bohrRawRadius lam)⁻¹ * ∑ j : Fin p.1,
    (((p.2 j : ℝ) + 1) ^ 2 * ∏ i : Fin p.1, wallChebR lam ^ (p.2 i + 1))

theorem bohrMehlerLogCoeff_nonneg {lam : ℝ} (hl : 0 < lam) (m : ℕ) :
    0 ≤ bohrMehlerLogCoeff lam m := by
  unfold bohrMehlerLogCoeff
  have hq0 : 0 < canonicalHeatQ lam := Real.exp_pos _
  have hq1 : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hden : 0 < 1 - canonicalHeatQ lam ^ (m + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m))
  positivity

theorem wallGCoeff_nonneg {lam : ℝ} (hl : 0 < lam) (p : WallIdx) :
    0 ≤ wallGCoeff hl p := by
  unfold wallGCoeff
  have hprod : 0 ≤ ∏ i : Fin p.1, bohrMehlerLogCoeff lam (p.2 i) :=
    Finset.prod_nonneg fun i _ => bohrMehlerLogCoeff_nonneg hl (p.2 i)
  positivity

theorem wallGBd_nonneg (lam : ℝ) (p : WallIdx) :
    0 ≤ wallGBd lam p :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (wallChebR_ge_one lam)) _

theorem wallGLip_nonneg {lam : ℝ} (hl : 0 < lam) (p : WallIdx) :
    0 ≤ wallGLip lam p := by
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  unfold wallGLip
  exact mul_nonneg (inv_nonneg.mpr ha.le)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (wallGBd_nonneg lam p))

theorem wallGFun_abs_le {lam : ℝ} (hl : 0 < lam) (p : WallIdx) {x : ℝ} (hx : |x| ≤ wall lam) :
    |wallGFun lam p x| ≤ wallGBd lam p := by
  have ha_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have haw_nn : 0 ≤ Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam)) :=
    Real.arcosh_nonneg (bohr_raw_wall_factor_ge_one _)
  have hx' : |x / bohrRawRadius lam| ≤ Real.cosh (Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam))) := by
    rw [Real.cosh_arcosh (bohr_raw_wall_factor_ge_one _), abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos, mul_comm]
    exact hx
  unfold wallGFun wallGBd wallChebR
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
  simpa using (chebT_cosh_bound_and_lipschitz (p.2 i + 1) haw_nn).1 (x / bohrRawRadius lam) hx'

theorem wallGFun_lipschitz {lam : ℝ} (hl : 0 < lam) (p : WallIdx) {x₁ x₂ : ℝ}
    (hx₁ : |x₁| ≤ wall lam) (hx₂ : |x₂| ≤ wall lam) :
    |wallGFun lam p x₁ - wallGFun lam p x₂| ≤ wallGLip lam p * |x₁ - x₂| := by
  have ha_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have haw_nn : 0 ≤ Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam)) :=
    Real.arcosh_nonneg (bohr_raw_wall_factor_ge_one _)
  have hx₁' : |x₁ / bohrRawRadius lam| ≤ Real.cosh (Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam))) := by
    rw [Real.cosh_arcosh (bohr_raw_wall_factor_ge_one _), abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos, mul_comm]
    exact hx₁
  have hx₂' : |x₂ / bohrRawRadius lam| ≤ Real.cosh (Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam))) := by
    rw [Real.cosh_arcosh (bohr_raw_wall_factor_ge_one _), abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos, mul_comm]
    exact hx₂
  -- Generic finite product telescoping bound:
  have hprod_sub : ∀ (k : ℕ) (f g : Fin k → ℝ) (B L : Fin k → ℝ),
      (∀ i, 0 ≤ B i) → (∀ i, |f i| ≤ B i) → (∀ i, |g i| ≤ B i) → (∀ i, |f i - g i| ≤ L i) →
      |∏ i : Fin k, f i - ∏ i : Fin k, g i| ≤ ∑ j : Fin k, L j * ∏ i ∈ Finset.univ.erase j, B i := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ _; simp
    | succ m ih =>
      intro f g B L hB hf hg hfg
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
      have hsplit : f 0 * (∏ i : Fin m, f i.succ) - g 0 * (∏ i : Fin m, g i.succ) =
          (f 0 - g 0) * (∏ i : Fin m, f i.succ) + g 0 * ((∏ i : Fin m, f i.succ) - (∏ i : Fin m, g i.succ)) := by ring
      rw [hsplit]
      have h1 : |(f 0 - g 0) * ∏ i : Fin m, f i.succ| ≤ L 0 * ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), B i := by
        rw [abs_mul, Finset.abs_prod]
        have heq : (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), B i) = ∏ i : Fin m, B i.succ := by
          symm
          refine Finset.prod_nbij (fun i : Fin m => i.succ)
            (fun i _ => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun i hi => by
              have hne : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp hi)).1
              obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hne
              exact ⟨j', Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
            (fun _ _ => rfl)
        rw [heq]
        exact mul_le_mul (hfg 0) (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hf i.succ)
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hfg 0))
      have h2 : |g 0 * ((∏ i : Fin m, f i.succ) - (∏ i : Fin m, g i.succ))| ≤
          ∑ j : Fin m, L j.succ * ∏ i ∈ Finset.univ.erase j.succ, B i := by
        rw [abs_mul]
        have hih := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => B i.succ) (fun i => L i.succ)
          (fun i => hB i.succ) (fun i => hf i.succ) (fun i => hg i.succ) (fun i => hfg i.succ)
        calc |g 0| * |∏ i : Fin m, f i.succ - ∏ i : Fin m, g i.succ|
            ≤ B 0 * ∑ j : Fin m, L j.succ * ∏ i ∈ Finset.univ.erase j, B i.succ :=
              mul_le_mul (hg 0) hih (abs_nonneg _) (hB 0)
          _ = ∑ j : Fin m, L j.succ * (B 0 * ∏ i ∈ Finset.univ.erase j, B i.succ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin m, L j.succ * ∏ i ∈ Finset.univ.erase j.succ, B i := by
              refine Finset.sum_congr rfl fun j _ => congrArg (L j.succ * ·) ?_
              have hmem : (0 : Fin (m + 1)) ∈ Finset.univ.erase j.succ :=
                Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
              rw [← Finset.mul_prod_erase _ _ hmem]
              congr 1
              refine Finset.prod_nbij (fun i : Fin m => i.succ)
                (fun i hi => by
                  rw [Finset.mem_erase] at hi ⊢
                  exact ⟨Fin.succ_ne_zero i, Finset.mem_erase.mpr ⟨fun h => hi.1 (Fin.succ_injective _ h), Finset.mem_univ _⟩⟩)
                (fun _ _ _ _ h => Fin.succ_injective _ h)
                (fun i hi => by
                  have h1 := Finset.mem_erase.mp (Finset.mem_coe.mp hi)
                  have h2 := Finset.mem_erase.mp h1.2
                  obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero h1.1
                  exact ⟨j', Finset.mem_erase.mpr ⟨fun h => h2.1 (congrArg Fin.succ h), Finset.mem_univ _⟩, rfl⟩)
                (fun _ _ => rfl)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have h := hprod_sub p.1
    (fun i => (T ℝ ((p.2 i : ℤ) + 1)).eval (x₁ / bohrRawRadius lam))
    (fun i => (T ℝ ((p.2 i : ℤ) + 1)).eval (x₂ / bohrRawRadius lam))
    (fun i => wallChebR lam ^ (p.2 i + 1))
    (fun i => ((p.2 i : ℝ) + 1) ^ 2 * wallChebR lam ^ (p.2 i + 1) * ((bohrRawRadius lam)⁻¹ * |x₁ - x₂|))
    (fun i => by have := wallChebR_ge_one lam; positivity)
    (fun i => by simpa [wallChebR] using (chebT_cosh_bound_and_lipschitz (p.2 i + 1) haw_nn).1 _ hx₁')
    (fun i => by simpa [wallChebR] using (chebT_cosh_bound_and_lipschitz (p.2 i + 1) haw_nn).1 _ hx₂')
    (fun i => by
      have h1 := (chebT_cosh_bound_and_lipschitz (p.2 i + 1) haw_nn).2 _ _ hx₁' hx₂'
      have hdiv : |x₁ / bohrRawRadius lam - x₂ / bohrRawRadius lam| = (bohrRawRadius lam)⁻¹ * |x₁ - x₂| := by
        rw [← sub_div, abs_div, abs_of_pos ha_pos, div_eq_inv_mul]
      simpa [wallChebR, hdiv] using h1)
  refine h.trans_eq ?_
  unfold wallGLip
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod_er : wallChebR lam ^ (p.2 j + 1) * ∏ i ∈ Finset.univ.erase j, wallChebR lam ^ (p.2 i + 1) =
      ∏ i : Fin p.1, wallChebR lam ^ (p.2 i + 1) :=
    Finset.mul_prod_erase Finset.univ (fun i => wallChebR lam ^ (p.2 i + 1)) (Finset.mem_univ j)
  calc ((p.2 j : ℝ) + 1) ^ 2 * wallChebR lam ^ (p.2 j + 1) * ((bohrRawRadius lam)⁻¹ * |x₁ - x₂|) *
        ∏ i ∈ Finset.univ.erase j, wallChebR lam ^ (p.2 i + 1)
      = (bohrRawRadius lam)⁻¹ * (((p.2 j : ℝ) + 1) ^ 2 *
          (wallChebR lam ^ (p.2 j + 1) * ∏ i ∈ Finset.univ.erase j, wallChebR lam ^ (p.2 i + 1))) * |x₁ - x₂| := by ring
    _ = (bohrRawRadius lam)⁻¹ * (((p.2 j : ℝ) + 1) ^ 2 * ∏ i : Fin p.1, wallChebR lam ^ (p.2 i + 1)) * |x₁ - x₂| := by
        rw [hprod_er]

private theorem tsum_pi_prod_of_summable_norm (r : ℕ) (f : ℕ → ℝ) (hf : Summable (fun m => ‖f m‖)) :
    (∑' ms : Fin r → ℕ, ∏ i : Fin r, f (ms i)) = (∑' m : ℕ, f m) ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have htail_norm : Summable (fun ms : Fin m → ℕ => ‖∏ i : Fin m, f (ms i)‖) := by
      have h1 := summable_pi_prod_nonneg (k := m) (fun n => norm_nonneg (f n)) hf
      exact h1.congr fun ms => (norm_prod _ _).symm
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).tsum_eq]
    have hc : (∑' q : ℕ × (Fin m → ℕ), ∏ i : Fin (m + 1), f ((Fin.consEquiv (fun _ => ℕ) q) i)) =
        ∑' q : ℕ × (Fin m → ℕ), f q.1 * ∏ i : Fin m, f (q.2 i) :=
      tsum_congr fun q => by simp [Fin.prod_univ_succ]
    rw [hc, ← tsum_mul_tsum_of_summable_norm hf htail_norm, ih, pow_succ']

private theorem wallG_log_sum_and_weights_summable {lam : ℝ} (hl : 0 < lam) :
    (∀ d : ℕ, Summable (fun m : ℕ => ((m : ℝ) + 1) ^ d * bohrMehlerLogCoeff lam m * wallChebR lam ^ (2 * (m + 1)))) ∧
    Summable (fun p : WallIdx => wallGCoeff hl p * wallGBd lam p ^ 2) ∧
    Summable (fun p : WallIdx => wallGCoeff hl p * wallGLip lam p * wallGBd lam p) := by
  let q := canonicalHeatQ lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hrw1 : 1 ≤ wallChebR lam := wallChebR_ge_one lam
  have hqrw : q ^ 2 * wallChebR lam ^ 2 < 1 := by
    have hsq : wallChebR lam ^ 2 ≤ chebR lam ^ 2 := pow_le_pow_left₀ (by positivity) (wallChebR_lt_chebR hl).le 2
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg q)).trans_lt (q_sq_mul_chebR_sq_lt_one hl)
  have hlog_sum : ∀ d : ℕ, Summable (fun m : ℕ => ((m : ℝ) + 1) ^ d * bohrMehlerLogCoeff lam m * wallChebR lam ^ (2 * (m + 1))) := fun d => by
    have hgeom : Summable (fun m : ℕ => (2 / (1 - q)) * (((m : ℝ) + 1) ^ d * (q ^ 2 * wallChebR lam ^ 2) ^ m)) :=
      (summable_add_one_pow_mul_geom_nat d (by positivity) hqrw).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by have := bohrMehlerLogCoeff_nonneg hl m; positivity) (fun m => ?_) hgeom
    unfold bohrMehlerLogCoeff
    have h1mq : 0 < 1 - q := sub_pos.mpr hq1
    have hden_ge : 1 - q ≤ ((m : ℝ) + 1) * (1 - q ^ (m + 1)) := by
      have hqm : q ^ (m + 1) ≤ q := by rw [pow_succ']; exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
      calc 1 - q = 1 * (1 - q) := (one_mul _).symm
        _ ≤ ((m : ℝ) + 1) * (1 - q ^ (m + 1)) := mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith) h1mq.le (by positivity)
    have hdiv : 2 * (q ^ 2) ^ (m + 1) / (((m : ℝ) + 1) * (1 - q ^ (m + 1))) ≤ (2 / (1 - q)) * (q ^ 2) ^ (m + 1) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) h1mq hden_ge
    have hpow_le : (q ^ 2 * wallChebR lam ^ 2) ^ (m + 1) ≤ (q ^ 2 * wallChebR lam ^ 2) ^ m := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hqrw.le
    calc ((m : ℝ) + 1) ^ d * (2 * (q ^ 2) ^ (m + 1) / (((m : ℝ) + 1) * (1 - q ^ (m + 1)))) * wallChebR lam ^ (2 * (m + 1))
        ≤ ((m : ℝ) + 1) ^ d * ((2 / (1 - q)) * (q ^ 2) ^ (m + 1)) * wallChebR lam ^ (2 * (m + 1)) := by gcongr
      _ = (2 / (1 - q)) * (((m : ℝ) + 1) ^ d * (q ^ 2 * wallChebR lam ^ 2) ^ (m + 1)) := by rw [pow_mul, mul_pow]; ring
      _ ≤ (2 / (1 - q)) * (((m : ℝ) + 1) ^ d * (q ^ 2 * wallChebR lam ^ 2) ^ m) := by gcongr
  let A0 : ℝ := ∑' m : ℕ, bohrMehlerLogCoeff lam m * wallChebR lam ^ (2 * (m + 1))
  let A2 : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * bohrMehlerLogCoeff lam m * wallChebR lam ^ (2 * (m + 1))
  have hA0_nn : 0 ≤ A0 := tsum_nonneg fun m => by have := bohrMehlerLogCoeff_nonneg hl m; positivity
  have hA2_nn : 0 ≤ A2 := tsum_nonneg fun m => by have := bohrMehlerLogCoeff_nonneg hl m; positivity
  obtain ⟨C0, hC0_def⟩ : ∃ x : ℝ, x = Real.sqrt (bohrMehlerKernel lam 0 0) *
      Real.exp (-(∑' m : ℕ, bohrMehlerLogCoeff lam m *
        ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0))) := ⟨_, rfl⟩
  have hC0_nn : 0 ≤ C0 := by rw [hC0_def]; positivity
  -- Summability of `p ↦ wallGCoeff hl p * wallGBd lam p ^ 2`:
  have hsum_sup : Summable (fun p : WallIdx => wallGCoeff hl p * wallGBd lam p ^ 2) := by
    rw [summable_sigma_of_nonneg (fun p => mul_nonneg (wallGCoeff_nonneg hl p) (sq_nonneg _))]
    have hinner : ∀ k : ℕ, Summable (fun ms : Fin k → ℕ =>
        wallGCoeff hl ⟨k, ms⟩ * wallGBd lam ⟨k, ms⟩ ^ 2) ∧
        (∑' ms : Fin k → ℕ, wallGCoeff hl ⟨k, ms⟩ * wallGBd lam ⟨k, ms⟩ ^ 2) =
          C0 * ((k.factorial : ℝ)⁻¹ * A0 ^ k) := fun k => by
      have hf : Summable (fun m : ℕ => bohrMehlerLogCoeff lam m * wallChebR lam ^ (2 * (m + 1))) := by
        simpa using hlog_sum 0
      have hpi := summable_pi_prod_nonneg (k := k) (fun m => by have := bohrMehlerLogCoeff_nonneg hl m; positivity) hf
      have hrew : ∀ ms : Fin k → ℕ, wallGCoeff hl ⟨k, ms⟩ * wallGBd lam ⟨k, ms⟩ ^ 2 =
          (C0 * (k.factorial : ℝ)⁻¹) * ∏ i : Fin k, (bohrMehlerLogCoeff lam (ms i) * wallChebR lam ^ (2 * (ms i + 1))) := fun ms => by
        unfold wallGCoeff wallGBd; rw [← hC0_def]
        rw [← Finset.prod_pow, Finset.prod_mul_distrib]
        have hsq : ∀ i : Fin k, (wallChebR lam ^ (ms i + 1)) ^ 2 = wallChebR lam ^ (2 * (ms i + 1)) := fun i => by
          rw [← pow_mul, mul_comm]
        simp_rw [hsq]; ring
      refine ⟨(hpi.mul_left _).congr fun ms => (hrew ms).symm, ?_⟩
      simp_rw [hrew, tsum_mul_left, tsum_pi_prod_nonneg (fun m => by have := bohrMehlerLogCoeff_nonneg hl m; positivity) hf]
      ring
    refine ⟨fun k => (hinner k).1, ?_⟩
    simp_rw [fun k => (hinner k).2]
    exact ((Real.summable_pow_div_factorial A0).congr fun k => by rw [div_eq_inv_mul]).mul_left C0
  -- Summability of `p ↦ wallGCoeff hl p * wallGLip lam p * wallGBd lam p`:
  have hsum_lip : Summable (fun p : WallIdx => wallGCoeff hl p * wallGLip lam p * wallGBd lam p) := by
    have ha_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
    rw [summable_sigma_of_nonneg (fun p => by
      have h1 := wallGCoeff_nonneg hl p
      have h2 : 0 ≤ wallGLip lam p := mul_nonneg (inv_nonneg.mpr ha_pos.le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity))
      have h3 : 0 ≤ wallGBd lam p := Finset.prod_nonneg fun _ _ => by positivity
      positivity)]
    have hinner : ∀ k : ℕ, Summable (fun ms : Fin k → ℕ =>
        wallGCoeff hl ⟨k, ms⟩ * wallGLip lam ⟨k, ms⟩ * wallGBd lam ⟨k, ms⟩) ∧
        (∑' ms : Fin k → ℕ, wallGCoeff hl ⟨k, ms⟩ * wallGLip lam ⟨k, ms⟩ * wallGBd lam ⟨k, ms⟩) =
          C0 * (bohrRawRadius lam)⁻¹ * ((k.factorial : ℝ)⁻¹ * ((k : ℝ) * A2 * A0 ^ (k - 1))) := fun k => by
      cases k with
      | zero =>
        refine ⟨Summable.of_finite, ?_⟩
        simp [wallGLip]
      | succ m =>
        have hf0 : Summable (fun n : ℕ => bohrMehlerLogCoeff lam n * wallChebR lam ^ (2 * (n + 1))) := by
          simpa using hlog_sum 0
        have hf2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * bohrMehlerLogCoeff lam n * wallChebR lam ^ (2 * (n + 1))) :=
          hlog_sum 2
        have hsingle : ∀ j : Fin (m + 1),
            Summable (fun ms : Fin (m + 1) → ℕ => ((ms j : ℝ) + 1) ^ 2 *
              ∏ i : Fin (m + 1), (bohrMehlerLogCoeff lam (ms i) * wallChebR lam ^ (2 * (ms i + 1)))) ∧
            (∑' ms : Fin (m + 1) → ℕ, ((ms j : ℝ) + 1) ^ 2 *
              ∏ i : Fin (m + 1), (bohrMehlerLogCoeff lam (ms i) * wallChebR lam ^ (2 * (ms i + 1)))) =
              A2 * A0 ^ m := fun j => by
          let eJ : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
            (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).trans (Equiv.piCongrLeft' (fun _ => ℕ) (Equiv.swap 0 j))
          have hpi_m := summable_pi_prod_nonneg (k := m) (fun n => by have := bohrMehlerLogCoeff_nonneg hl n; positivity) hf0
          have hprod := hf2.mul_of_nonneg hpi_m (fun n => by have := bohrMehlerLogCoeff_nonneg hl n; positivity)
            (fun ns => Finset.prod_nonneg fun i _ => by have := bohrMehlerLogCoeff_nonneg hl (ns i); positivity)
          have hrew : ∀ q : ℕ × (Fin m → ℕ),
              ((eJ q j : ℝ) + 1) ^ 2 * ∏ i : Fin (m + 1), (bohrMehlerLogCoeff lam (eJ q i) * wallChebR lam ^ (2 * (eJ q i + 1))) =
              (((q.1 : ℝ) + 1) ^ 2 * bohrMehlerLogCoeff lam q.1 * wallChebR lam ^ (2 * (q.1 + 1))) *
                ∏ i : Fin m, (bohrMehlerLogCoeff lam (q.2 i) * wallChebR lam ^ (2 * (q.2 i + 1))) := fun q => by
            have hej : eJ q j = q.1 := by simp [eJ]
            rw [hej, ← Equiv.prod_comp (Equiv.swap 0 j) (fun i => bohrMehlerLogCoeff lam (eJ q i) * wallChebR lam ^ (2 * (eJ q i + 1))),
              Fin.prod_univ_succ]
            have h0 : eJ q (Equiv.swap 0 j 0) = q.1 := by simp [eJ]
            have hs : ∀ i : Fin m, eJ q (Equiv.swap 0 j i.succ) = q.2 i := fun i => by simp [eJ]
            simp_rw [h0, hs]; ring
          refine ⟨(eJ.summable_iff).mp (hprod.congr fun q => (hrew q).symm), ?_⟩
          rw [← eJ.tsum_eq]
          simp_rw [hrew]
          rw [hprod.tsum_prod]
          simp_rw [tsum_mul_left, tsum_pi_prod_nonneg (fun n => by have := bohrMehlerLogCoeff_nonneg hl n; positivity) hf0,
            tsum_mul_right]
          rfl
        have hrew : ∀ ms : Fin (m + 1) → ℕ,
            wallGCoeff hl ⟨m + 1, ms⟩ * wallGLip lam ⟨m + 1, ms⟩ * wallGBd lam ⟨m + 1, ms⟩ =
            (C0 * (bohrRawRadius lam)⁻¹ * ((Nat.factorial (m + 1) : ℝ)⁻¹)) *
              ∑ j : Fin (m + 1), ((ms j : ℝ) + 1) ^ 2 *
                ∏ i : Fin (m + 1), (bohrMehlerLogCoeff lam (ms i) * wallChebR lam ^ (2 * (ms i + 1))) := fun ms => by
          unfold wallGCoeff wallGLip wallGBd; rw [← hC0_def]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsq : (∏ i : Fin (m + 1), wallChebR lam ^ (ms i + 1)) * (∏ i : Fin (m + 1), wallChebR lam ^ (ms i + 1)) =
              ∏ i : Fin (m + 1), wallChebR lam ^ (2 * (ms i + 1)) := by
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => by rw [← pow_add, two_mul]
          rw [Finset.prod_mul_distrib]
          calc C0 * ((Nat.factorial (m + 1) : ℝ)⁻¹ * ∏ i, bohrMehlerLogCoeff lam (ms i)) *
                ((bohrRawRadius lam)⁻¹ * (((ms j : ℝ) + 1) ^ 2 * ∏ i, wallChebR lam ^ (ms i + 1))) *
                ∏ i, wallChebR lam ^ (ms i + 1)
              = C0 * (bohrRawRadius lam)⁻¹ * (Nat.factorial (m + 1) : ℝ)⁻¹ *
                (((ms j : ℝ) + 1) ^ 2 * (∏ i, bohrMehlerLogCoeff lam (ms i)) *
                  ((∏ i, wallChebR lam ^ (ms i + 1)) * ∏ i, wallChebR lam ^ (ms i + 1))) := by ring
            _ = _ := by rw [hsq]; ring
        have hsum_f : Summable (fun ms : Fin (m + 1) → ℕ => ∑ j : Fin (m + 1), ((ms j : ℝ) + 1) ^ 2 *
            ∏ i : Fin (m + 1), (bohrMehlerLogCoeff lam (ms i) * wallChebR lam ^ (2 * (ms i + 1)))) :=
          summable_sum fun j _ => (hsingle j).1
        refine ⟨(hsum_f.mul_left _).congr fun ms => (hrew ms).symm, ?_⟩
        simp_rw [hrew, tsum_mul_left, Summable.tsum_finsetSum (fun j _ => (hsingle j).1)]
        simp_rw [fun j => (hsingle j).2]
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    refine ⟨fun k => (hinner k).1, ?_⟩
    simp_rw [fun k => (hinner k).2]
    have hshift : Summable (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * A2 * A0 ^ k)) := by
      have h1 := (Real.summable_pow_div_factorial A0).mul_left A2
      refine h1.congr fun k => ?_
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, div_eq_inv_mul]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk1]
    have hfull : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ((k : ℝ) * A2 * A0 ^ (k - 1))) :=
      (summable_nat_add_iff 1).mp (hshift.congr fun k => by simp)
    exact hfull.mul_left (C0 * (bohrRawRadius lam)⁻¹)
  exact ⟨hlog_sum, hsum_sup, hsum_lip⟩

/-- Summability of the separated wall expansion weights (both sup and Lipschitz envelopes) and exact
evaluation to `nativeGKernel lam x y` on the entire wall box `[-wall lam, wall lam]²`. -/
theorem nativeGKernel_wall_separated {lam : ℝ} (hl : 0 < lam) :
    Summable (fun p : WallIdx => wallGCoeff hl p * wallGBd lam p ^ 2) ∧
    Summable (fun p : WallIdx => wallGCoeff hl p * wallGLip lam p * wallGBd lam p) ∧
    ∀ x y : ℝ, |x| ≤ wall lam → |y| ≤ wall lam →
      HasSum (fun p : WallIdx => wallGCoeff hl p * wallGFun lam p x * wallGFun lam p y)
        (nativeGKernel lam x y) := by
  obtain ⟨hlog_sum, hsum_sup, hsum_lip⟩ := wallG_log_sum_and_weights_summable hl
  obtain ⟨C0, hC0_def⟩ : ∃ x : ℝ, x = Real.sqrt (bohrMehlerKernel lam 0 0) *
      Real.exp (-(∑' m : ℕ, bohrMehlerLogCoeff lam m *
        ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0))) := ⟨_, rfl⟩
  refine ⟨hsum_sup, hsum_lip, fun x y hx hy => ?_⟩
  have hser := bohr_mehler_wall_log_series hl hx hy
  have hK0_pos : 0 < bohrMehlerKernel lam 0 0 := bohr_mehler_kernel_pos hl (by simp) (by simp)
  have hsum_xy : Summable (fun m : ℕ => bohrMehlerLogCoeff lam m *
      ((T ℝ ((m : ℤ) + 1)).eval (x / bohrRawRadius lam) * (T ℝ ((m : ℤ) + 1)).eval (y / bohrRawRadius lam))) := by
    refine Summable.of_norm_bounded (by simpa using hlog_sum 0) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bohrMehlerLogCoeff_nonneg hl m)]
    have haw_nn : 0 ≤ Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam)) :=
      Real.arcosh_nonneg (bohr_raw_wall_factor_ge_one _)
    have ha_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
    have hx' : |x / bohrRawRadius lam| ≤ Real.cosh (Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam))) := by
      rw [Real.cosh_arcosh (bohr_raw_wall_factor_ge_one _), abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos, mul_comm]; exact hx
    have hy' : |y / bohrRawRadius lam| ≤ Real.cosh (Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam))) := by
      rw [Real.cosh_arcosh (bohr_raw_wall_factor_ge_one _), abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos, mul_comm]; exact hy
    have h1 := (chebT_cosh_bound_and_lipschitz (m + 1) haw_nn).1 _ hx'
    have h2 := (chebT_cosh_bound_and_lipschitz (m + 1) haw_nn).1 _ hy'
    calc bohrMehlerLogCoeff lam m * (|(T ℝ ((m : ℤ) + 1)).eval (x / bohrRawRadius lam)| *
            |(T ℝ ((m : ℤ) + 1)).eval (y / bohrRawRadius lam)|)
        ≤ bohrMehlerLogCoeff lam m * (wallChebR lam ^ (m + 1) * wallChebR lam ^ (m + 1)) := by
          have h1' : |(T ℝ ((m : ℤ) + 1)).eval (x / bohrRawRadius lam)| ≤ wallChebR lam ^ (m + 1) := by simpa [wallChebR] using h1
          have h2' : |(T ℝ ((m : ℤ) + 1)).eval (y / bohrRawRadius lam)| ≤ wallChebR lam ^ (m + 1) := by simpa [wallChebR] using h2
          have hrw0 : 0 ≤ wallChebR lam := le_trans zero_le_one (wallChebR_ge_one lam)
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1' h2' (abs_nonneg _) (pow_nonneg hrw0 _)) (bohrMehlerLogCoeff_nonneg hl m)
      _ = bohrMehlerLogCoeff lam m * wallChebR lam ^ (2 * (m + 1)) := by rw [← pow_add, two_mul]
  have hsum_00 : Summable (fun m : ℕ => bohrMehlerLogCoeff lam m *
      ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0)) := by
    refine Summable.of_norm_bounded (bohr_mehler_log_price_summable hl) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bohrMehlerLogCoeff_nonneg hl m)]
    exact mul_le_of_le_one_right (bohrMehlerLogCoeff_nonneg hl m)
      (mul_le_one₀ (abs_eval_T_real_le_one _ (by simp)) (abs_nonneg _) (abs_eval_T_real_le_one _ (by simp)))
  let S_xy : ℝ := ∑' m : ℕ, bohrMehlerLogCoeff lam m *
    ((T ℝ ((m : ℤ) + 1)).eval (x / bohrRawRadius lam) * (T ℝ ((m : ℤ) + 1)).eval (y / bohrRawRadius lam))
  have hG_eq : nativeGKernel lam x y = C0 * Real.exp S_xy := by
    have hlog_eq : (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam x y / bohrMehlerKernel lam 0 0) =
        S_xy - ∑' m : ℕ, bohrMehlerLogCoeff lam m * ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0) := by
      rw [← hser.2.tsum_eq]
      have hrew : (fun m : ℕ => bohrMehlerLogCoeff lam m *
          ((T ℝ ((m : ℤ) + 1)).eval (x / bohrRawRadius lam) * (T ℝ ((m : ℤ) + 1)).eval (y / bohrRawRadius lam) -
           (T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0)) =
          fun m => bohrMehlerLogCoeff lam m * ((T ℝ ((m : ℤ) + 1)).eval (x / bohrRawRadius lam) *
              (T ℝ ((m : ℤ) + 1)).eval (y / bohrRawRadius lam)) -
            bohrMehlerLogCoeff lam m * ((T ℝ ((m : ℤ) + 1)).eval 0 * (T ℝ ((m : ℤ) + 1)).eval 0) := funext fun m => by ring
      rw [hrew, hsum_xy.tsum_sub hsum_00]
    have hsqrt : nativeGKernel lam x y = Real.sqrt (bohrMehlerKernel lam 0 0) *
        Real.exp ((1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam x y / bohrMehlerKernel lam 0 0)) := by
      have hdiv : 0 < bohrMehlerKernel lam x y / bohrMehlerKernel lam 0 0 := div_pos hser.1 hK0_pos
      have hexp : Real.exp ((1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam x y / bohrMehlerKernel lam 0 0)) =
          Real.sqrt (bohrMehlerKernel lam x y / bohrMehlerKernel lam 0 0) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv, mul_comm]
      rw [hexp, Real.sqrt_div hser.1.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hK0_pos).ne']; rfl
    rw [hsqrt, hlog_eq, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp S_xy), ← mul_assoc, ← hC0_def]
  rw [hG_eq]
  have hsum_all : Summable (fun p : WallIdx => wallGCoeff hl p * wallGFun lam p x * wallGFun lam p y) := by
    refine Summable.of_norm_bounded hsum_sup fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wallGCoeff_nonneg hl p)]
    calc wallGCoeff hl p * |wallGFun lam p x| * |wallGFun lam p y|
        ≤ wallGCoeff hl p * wallGBd lam p * wallGBd lam p := by
          have h1 := wallGFun_abs_le hl p hx; have h2 := wallGFun_abs_le hl p hy
          have hc := wallGCoeff_nonneg hl p; have hbd := wallGBd_nonneg lam p; gcongr
      _ = wallGCoeff hl p * wallGBd lam p ^ 2 := by ring
  have htsum_eq : (∑' p : WallIdx, wallGCoeff hl p * wallGFun lam p x * wallGFun lam p y) = C0 * Real.exp S_xy := by
    rw [hsum_all.tsum_sigma' (fun k => hsum_all.comp_injective sigma_mk_injective)]
    have hk_eq : ∀ k : ℕ, (∑' ms : Fin k → ℕ, wallGCoeff hl ⟨k, ms⟩ * wallGFun lam ⟨k, ms⟩ x * wallGFun lam ⟨k, ms⟩ y) =
        C0 * (S_xy ^ k / (k.factorial : ℝ)) := fun k => by
      have hrew : ∀ ms : Fin k → ℕ, wallGCoeff hl ⟨k, ms⟩ * wallGFun lam ⟨k, ms⟩ x * wallGFun lam ⟨k, ms⟩ y =
          (C0 * (k.factorial : ℝ)⁻¹) * ∏ i : Fin k, (bohrMehlerLogCoeff lam (ms i) *
            ((T ℝ ((ms i : ℤ) + 1)).eval (x / bohrRawRadius lam) * (T ℝ ((ms i : ℤ) + 1)).eval (y / bohrRawRadius lam))) := fun ms => by
        unfold wallGCoeff wallGFun; rw [← hC0_def, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
      rw [tsum_congr hrew, tsum_mul_left, tsum_pi_prod_of_summable_norm k _ hsum_xy.norm]
      change C0 * (k.factorial : ℝ)⁻¹ * S_xy ^ k = C0 * (S_xy ^ k / (k.factorial : ℝ)); ring
    rw [tsum_congr hk_eq, tsum_mul_left]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact htsum_eq ▸ hsum_all.hasSum

/-- Continuity of `nativeGKernel lam` on `[-wall lam, wall lam] × [-wall lam, wall lam]`. -/
theorem continuousOn_nativeGKernel_wall {lam : ℝ} (hl : 0 < lam) :
    ContinuousOn (Function.uncurry (nativeGKernel lam))
      (Set.Icc (-wall lam) (wall lam) ×ˢ Set.Icc (-wall lam) (wall lam)) := by
  obtain ⟨hsup, hlip, hhas⟩ := nativeGKernel_wall_separated hl
  let L : ℝ := ∑' p : WallIdx, wallGCoeff hl p * wallGLip lam p * wallGBd lam p
  have hL_nn : 0 ≤ L := tsum_nonneg fun p => by
    have ha := (bohr_raw_radius_lt_wall hl).1
    have h1 := wallGCoeff_nonneg hl p
    have h2 : 0 ≤ wallGLip lam p := wallGLip_nonneg hl p
    have h3 : 0 ≤ wallGBd lam p := wallGBd_nonneg lam p
    positivity
  have hlip_pt : ∀ a b : ℝ × ℝ,
      a ∈ Set.Icc (-wall lam) (wall lam) ×ˢ Set.Icc (-wall lam) (wall lam) →
      b ∈ Set.Icc (-wall lam) (wall lam) ×ˢ Set.Icc (-wall lam) (wall lam) →
      |nativeGKernel lam a.1 a.2 - nativeGKernel lam b.1 b.2| ≤ L * (|a.1 - b.1| + |a.2 - b.2|) := fun a b ha hb => by
    have ha1 : |a.1| ≤ wall lam := abs_le.mpr ha.1
    have ha2 : |a.2| ≤ wall lam := abs_le.mpr ha.2
    have hb1 : |b.1| ≤ wall lam := abs_le.mpr hb.1
    have hb2 : |b.2| ≤ wall lam := abs_le.mpr hb.2
    have hdiff := (hhas a.1 a.2 ha1 ha2).sub (hhas b.1 b.2 hb1 hb2)
    rw [← hdiff.tsum_eq]
    have hmaj : Summable (fun p : WallIdx => (wallGCoeff hl p * wallGLip lam p * wallGBd lam p) * (|a.1 - b.1| + |a.2 - b.2|)) :=
      hlip.mul_right _
    have hbd : ∀ p : WallIdx,
        |wallGCoeff hl p * wallGFun lam p a.1 * wallGFun lam p a.2 -
          wallGCoeff hl p * wallGFun lam p b.1 * wallGFun lam p b.2| ≤
        (wallGCoeff hl p * wallGLip lam p * wallGBd lam p) * (|a.1 - b.1| + |a.2 - b.2|) := fun p => by
      have hsp : wallGCoeff hl p * wallGFun lam p a.1 * wallGFun lam p a.2 -
          wallGCoeff hl p * wallGFun lam p b.1 * wallGFun lam p b.2 =
          wallGCoeff hl p * ((wallGFun lam p a.1 - wallGFun lam p b.1) * wallGFun lam p a.2 +
            wallGFun lam p b.1 * (wallGFun lam p a.2 - wallGFun lam p b.2)) := by ring
      rw [hsp, abs_mul, abs_of_nonneg (wallGCoeff_nonneg hl p)]
      have h1 : |(wallGFun lam p a.1 - wallGFun lam p b.1) * wallGFun lam p a.2| ≤
          wallGLip lam p * wallGBd lam p * |a.1 - b.1| := by
        rw [abs_mul]
        calc |wallGFun lam p a.1 - wallGFun lam p b.1| * |wallGFun lam p a.2|
            ≤ (wallGLip lam p * |a.1 - b.1|) * wallGBd lam p :=
              mul_le_mul (wallGFun_lipschitz hl p ha1 hb1) (wallGFun_abs_le hl p ha2) (abs_nonneg _)
                ((abs_nonneg _).trans (wallGFun_lipschitz hl p ha1 hb1))
          _ = _ := by ring
      have h2 : |wallGFun lam p b.1 * (wallGFun lam p a.2 - wallGFun lam p b.2)| ≤
          wallGLip lam p * wallGBd lam p * |a.2 - b.2| := by
        rw [abs_mul]
        calc |wallGFun lam p b.1| * |wallGFun lam p a.2 - wallGFun lam p b.2|
            ≤ wallGBd lam p * (wallGLip lam p * |a.2 - b.2|) :=
              mul_le_mul (wallGFun_abs_le hl p hb1) (wallGFun_lipschitz hl p ha2 hb2) (abs_nonneg _)
                ((abs_nonneg _).trans (wallGFun_abs_le hl p hb1))
          _ = _ := by ring
      calc wallGCoeff hl p * |(wallGFun lam p a.1 - wallGFun lam p b.1) * wallGFun lam p a.2 +
              wallGFun lam p b.1 * (wallGFun lam p a.2 - wallGFun lam p b.2)|
          ≤ wallGCoeff hl p * (wallGLip lam p * wallGBd lam p * |a.1 - b.1| +
              wallGLip lam p * wallGBd lam p * |a.2 - b.2|) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (wallGCoeff_nonneg hl p)
        _ = _ := by ring
    calc |∑' p : WallIdx, (wallGCoeff hl p * wallGFun lam p a.1 * wallGFun lam p a.2 -
            wallGCoeff hl p * wallGFun lam p b.1 * wallGFun lam p b.2)|
        ≤ ∑' p : WallIdx, |wallGCoeff hl p * wallGFun lam p a.1 * wallGFun lam p a.2 -
            wallGCoeff hl p * wallGFun lam p b.1 * wallGFun lam p b.2| := by
          have hbd' : ∀ p : WallIdx, ‖wallGCoeff hl p * wallGFun lam p a.1 * wallGFun lam p a.2 -
              wallGCoeff hl p * wallGFun lam p b.1 * wallGFun lam p b.2‖ ≤
              (wallGCoeff hl p * wallGLip lam p * wallGBd lam p) * (|a.1 - b.1| + |a.2 - b.2|) := fun p => by
            simpa only [Real.norm_eq_abs] using hbd p
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd')
      _ ≤ ∑' p : WallIdx, (wallGCoeff hl p * wallGLip lam p * wallGBd lam p) * (|a.1 - b.1| + |a.2 - b.2|) :=
          Summable.tsum_le_tsum hbd (hmaj.of_nonneg_of_le (fun _ => abs_nonneg _) hbd) hmaj
      _ = L * (|a.1 - b.1| + |a.2 - b.2|) := tsum_mul_right
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / (2 * (L + 1)), by positivity, fun b hb hdist => ?_⟩
  rw [Real.dist_eq]
  have hd1 : |b.1 - a.1| < ε / (2 * (L + 1)) := by
    have := (le_max_left (dist b.1 a.1) (dist b.2 a.2)).trans_lt hdist; rwa [Real.dist_eq] at this
  have hd2 : |b.2 - a.2| < ε / (2 * (L + 1)) := by
    have := (le_max_right (dist b.1 a.1) (dist b.2 a.2)).trans_lt hdist; rwa [Real.dist_eq] at this
  calc |nativeGKernel lam b.1 b.2 - nativeGKernel lam a.1 a.2|
      ≤ L * (|b.1 - a.1| + |b.2 - a.2|) := hlip_pt b a hb ha
    _ ≤ (L + 1) * (|b.1 - a.1| + |b.2 - a.2|) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (L + 1) * (ε / (2 * (L + 1)) + ε / (2 * (L + 1))) := mul_lt_mul_of_pos_left (add_lt_add hd1 hd2) (by positivity)
    _ = ε := by field_simp [(by positivity : 0 < L + 1).ne']; ring

end WallDomainRegularity

/-! ### Section 2: `rawFourCycleObs4`, Trace-Diagonal `ℓ²` Difference Bound, Worst-Case Ceiling, and Quantile-to-Cell `J^{-2/3}` Bound -/

section RawFourCycleBounds

/-- 4-linear raw-coordinate four-cycle coordinate observable at `X : Fin D → ℝ`. -/
def rawFourCycleCoord4 (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) {h : ℕ}
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) (m : HeadIdx4 h) : ℂ :=
  ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e *
      M₁ b a * M₂ c b * M₃ e c * M₄ a e

/-- 4-linear `HsHead s h`-valued raw-coordinate four-cycle observable at `X : Fin D → ℝ`. -/
def rawFourCycleObs4 (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) (s h : ℕ)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) : HsHead s h :=
  (HsHead.toSubEquiv s h).symm
    ⟨hermCyclicProj h (rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄), hermCyclicProj_mem h _⟩

theorem rawFourCycleObs4_diag (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) (s h : ℕ)
    (M : Matrix (Fin D) (Fin D) ℂ) :
    rawFourCycleObs4 lam X s h M M M M = (HsHead.toSubEquiv s h).symm (rawFourCycleObs lam X h M) := rfl

theorem rawFourCycleObs4_slotRep {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) (s h : ℕ)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    rawFourCycleObs4 lam (slotRep hl hJ₀ hJ perm) s h M₁ M₂ M₃ M₄ =
      cellFourCycleObs4 hl hJ₀ hJ perm s h M₁ M₂ M₃ M₄ := rfl

/-- Diagonal entry norm bound `‖A i i‖ ≤ ‖A‖` for `Matrix.l2_opNorm`. -/
private theorem l2_opNorm_diag_entry_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
    ‖A i i‖ ≤ ‖A‖ := by
  let ei : EuclideanSpace ℂ (Fin D) := EuclideanSpace.single i (1 : ℂ)
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hmul : ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
      LinearMap.toContinuousLinearMap A ei) i = A i i := by
    change (A *ᵥ fun j => ei j) i = A i i
    simp [Matrix.mulVec, dotProduct, ei, EuclideanSpace.single_apply]
  have hle : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
      LinearMap.toContinuousLinearMap A ei) i‖ ≤
      ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
        LinearMap.toContinuousLinearMap A ei‖ :=
    PiLp.norm_apply_le _ i
  have hop := ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
      LinearMap.toContinuousLinearMap A).le_opNorm ei
  rw [hei, mul_one, ← Matrix.l2_opNorm_def] at hop
  rw [← hmul]; exact hle.trans hop

/-- Diagonal matrix `l2_opNorm` bound `‖Matrix.diagonal f‖ ≤ B`. -/
private theorem l2_opNorm_diagonal_le {D : ℕ} (f : Fin D → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ B) : ‖Matrix.diagonal f‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
      LinearMap.toContinuousLinearMap (Matrix.diagonal f)) x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
        LinearMap.toContinuousLinearMap (Matrix.diagonal f)) x‖ ^ 2 =
        ∑ i : Fin D, ‖(Matrix.diagonal f *ᵥ fun j => x j) i‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]; rfl
    rw [hlhs, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).mp hsq

/-- Trace-diagonal `ℓ²` Cauchy–Schwarz lemma:
`‖D⁻¹ ∑ a, d a * P a a‖ ≤ √(D⁻¹ ∑ a, ‖d a‖²) * ‖P‖`. -/
theorem norm_inv_dim_sum_diag_l2_le {D : ℕ} (hD : 0 < D) (d : Fin D → ℂ)
    (P : Matrix (Fin D) (Fin D) ℂ) :
    ‖((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, d a * P a a‖ ≤
      Real.sqrt ((D : ℝ)⁻¹ * ∑ a : Fin D, ‖d a‖ ^ 2) * ‖P‖ := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le)]
  have h1 : ‖∑ a : Fin D, d a * P a a‖ ≤ (∑ a : Fin D, ‖d a‖) * ‖P‖ := by
    calc ‖∑ a : Fin D, d a * P a a‖ ≤ ∑ a : Fin D, ‖d a * P a a‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin D, ‖d a‖ * ‖P‖ := Finset.sum_le_sum fun a _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (l2_opNorm_diag_entry_le P a) (norm_nonneg _)
      _ = (∑ a : Fin D, ‖d a‖) * ‖P‖ := (Finset.sum_mul _ _ _).symm
  have hcs : (D : ℝ)⁻¹ * ∑ a : Fin D, ‖d a‖ ≤ Real.sqrt ((D : ℝ)⁻¹ * ∑ a : Fin D, ‖d a‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin D))) (f := fun a => ‖d a‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hsq
    calc ((D : ℝ)⁻¹ * ∑ a : Fin D, ‖d a‖) ^ 2
        = (D : ℝ)⁻¹ ^ 2 * (∑ a : Fin D, ‖d a‖) ^ 2 := mul_pow _ _ 2
      _ ≤ (D : ℝ)⁻¹ ^ 2 * ((D : ℝ) * ∑ a : Fin D, ‖d a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (D : ℝ)⁻¹ * ∑ a : Fin D, ‖d a‖ ^ 2 := by field_simp [hDpos.ne']
  calc (D : ℝ)⁻¹ * ‖∑ a : Fin D, d a * P a a‖
      ≤ (D : ℝ)⁻¹ * ((∑ a : Fin D, ‖d a‖) * ‖P‖) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hDpos.le)
    _ = ((D : ℝ)⁻¹ * ∑ a : Fin D, ‖d a‖) * ‖P‖ := by ring
    _ ≤ Real.sqrt ((D : ℝ)⁻¹ * ∑ a : Fin D, ‖d a‖ ^ 2) * ‖P‖ := mul_le_mul_of_nonneg_right hcs (norm_nonneg _)

/-- Rank-1 four-cycle `ℓ²` bound when vertex `0` carries a difference vector `d` and vertices `1, 2, 3`
are uniformly bounded. -/
theorem norm_rankOne_fourCycle_l2_pos0 {D : ℕ} (hD : 0 < D)
    (d f₁ f₂ f₃ : Fin D → ℂ) {B₁ B₂ B₃ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hf₁ : ∀ i, ‖f₁ i‖ ≤ B₁) (hf₂ : ∀ i, ‖f₂ i‖ ≤ B₂) (hf₃ : ∀ i, ‖f₃ i‖ ≤ B₃)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    ‖((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      d a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤
      Real.sqrt ((D : ℝ)⁻¹ * ∑ a : Fin D, ‖d a‖ ^ 2) * B₁ * B₂ * B₃ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
  let P : Matrix (Fin D) (Fin D) ℂ :=
    M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁ * M₁
  have hsum : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        d a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
      ∑ a : Fin D, d a * P a a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [P, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun e _ => by ring
  rw [hsum]
  have hP : ‖P‖ ≤ B₁ * B₂ * B₃ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
    have hd1 := l2_opNorm_diagonal_le f₁ hB₁ hf₁
    have hd2 := l2_opNorm_diagonal_le f₂ hB₂ hf₂
    have hd3 := l2_opNorm_diagonal_le f₃ hB₃ hf₃
    calc ‖P‖ ≤ ‖M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁‖ * ‖M₁‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂‖ * ‖Matrix.diagonal f₁‖ * ‖M₁‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂‖ * ‖M₂‖ * ‖Matrix.diagonal f₁‖ * ‖M₁‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M₄ * Matrix.diagonal f₃ * M₃‖ * ‖Matrix.diagonal f₂‖ * ‖M₂‖ * ‖Matrix.diagonal f₁‖ * ‖M₁‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M₄ * Matrix.diagonal f₃‖ * ‖M₃‖ * ‖Matrix.diagonal f₂‖ * ‖M₂‖ * ‖Matrix.diagonal f₁‖ * ‖M₁‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M₄‖ * ‖Matrix.diagonal f₃‖ * ‖M₃‖ * ‖Matrix.diagonal f₂‖ * ‖M₂‖ * ‖Matrix.diagonal f₁‖ * ‖M₁‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖M₄‖ * B₃ * ‖M₃‖ * B₂ * ‖M₂‖ * B₁ * ‖M₁‖ := by gcongr
      _ = B₁ * B₂ * B₃ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by ring
  exact ((norm_inv_dim_sum_diag_l2_le hD d P).trans (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Universal rank-1 four-cycle `ℓ²` difference bound for ANY two 4-tuples `(f₀, f₁, f₂, f₃)` and
`(g₀, g₁, g₂, g₃)` on `Fin D`. -/
theorem norm_rankOne_fourCycle_sub_l2 {D : ℕ} (hD : 0 < D)
    (f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : Fin D → ℂ)
    {B₀ B₁ B₂ B₃ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hf₀ : ∀ i, ‖f₀ i‖ ≤ B₀) (hf₁ : ∀ i, ‖f₁ i‖ ≤ B₁) (hf₂ : ∀ i, ‖f₂ i‖ ≤ B₂) (hf₃ : ∀ i, ‖f₃ i‖ ≤ B₃)
    (hg₀ : ∀ i, ‖g₀ i‖ ≤ B₀) (hg₁ : ∀ i, ‖g₁ i‖ ≤ B₁) (hg₂ : ∀ i, ‖g₂ i‖ ≤ B₂) (hg₃ : ∀ i, ‖g₃ i‖ ≤ B₃)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    ‖((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      (f₀ a * f₁ b * f₂ c * f₃ e - g₀ a * g₁ b * g₂ c * g₃ e) * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤
      (Real.sqrt ((D : ℝ)⁻¹ * ∑ a : Fin D, ‖f₀ a - g₀ a‖ ^ 2) * B₁ * B₂ * B₃ +
       B₀ * Real.sqrt ((D : ℝ)⁻¹ * ∑ b : Fin D, ‖f₁ b - g₁ b‖ ^ 2) * B₂ * B₃ +
       B₀ * B₁ * Real.sqrt ((D : ℝ)⁻¹ * ∑ c : Fin D, ‖f₂ c - g₂ c‖ ^ 2) * B₃ +
       B₀ * B₁ * B₂ * Real.sqrt ((D : ℝ)⁻¹ * ∑ e : Fin D, ‖f₃ e - g₃ e‖ ^ 2)) *
        ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
  let S (u₀ u₁ u₂ u₃ : Fin D → ℂ) : ℂ :=
    ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      u₀ a * u₁ b * u₂ c * u₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e
  have htel : (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        (f₀ a * f₁ b * f₂ c * f₃ e - g₀ a * g₁ b * g₂ c * g₃ e) * M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
      S (fun a => f₀ a - g₀ a) f₁ f₂ f₃ + S g₀ (fun b => f₁ b - g₁ b) f₂ f₃ +
      S g₀ g₁ (fun c => f₂ c - g₂ c) f₃ + S g₀ g₁ g₂ (fun e => f₃ e - g₃ e) := by
    dsimp only [S]
    simp only [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
  rw [htel]
  have h0 : ‖S (fun a => f₀ a - g₀ a) f₁ f₂ f₃‖ ≤
      Real.sqrt ((D : ℝ)⁻¹ * ∑ a : Fin D, ‖f₀ a - g₀ a‖ ^ 2) * B₁ * B₂ * B₃ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ :=
    norm_rankOne_fourCycle_l2_pos0 hD _ f₁ f₂ f₃ hB₁ hB₂ hB₃ hf₁ hf₂ hf₃ M₁ M₂ M₃ M₄
  have h1 : ‖S g₀ (fun b => f₁ b - g₁ b) f₂ f₃‖ ≤
      B₀ * Real.sqrt ((D : ℝ)⁻¹ * ∑ b : Fin D, ‖f₁ b - g₁ b‖ ^ 2) * B₂ * B₃ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
    have hrot : S g₀ (fun b => f₁ b - g₁ b) f₂ f₃ =
        ((D : ℝ)⁻¹ : ℂ) * ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D, ∑ a : Fin D,
          (f₁ b - g₁ b) * f₂ c * f₃ e * g₀ a * M₂ c b * M₃ e c * M₄ a e * M₁ b a := by
      dsimp only [S]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrot]
    exact (norm_rankOne_fourCycle_l2_pos0 hD _ f₂ f₃ g₀ hB₂ hB₃ hB₀ hf₂ hf₃ hg₀ M₂ M₃ M₄ M₁).trans_eq (by ring)
  have h2 : ‖S g₀ g₁ (fun c => f₂ c - g₂ c) f₃‖ ≤
      B₀ * B₁ * Real.sqrt ((D : ℝ)⁻¹ * ∑ c : Fin D, ‖f₂ c - g₂ c‖ ^ 2) * B₃ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
    have hrot2 : S g₀ g₁ (fun c => f₂ c - g₂ c) f₃ =
        ((D : ℝ)⁻¹ : ℂ) * ∑ c : Fin D, ∑ e : Fin D, ∑ a : Fin D, ∑ b : Fin D,
          (f₂ c - g₂ c) * f₃ e * g₀ a * g₁ b * M₃ e c * M₄ a e * M₁ b a * M₂ c b := by
      dsimp only [S]; congr 1
      let eq4 : (Fin D × Fin D × Fin D × Fin D) ≃ (Fin D × Fin D × Fin D × Fin D) :=
        { toFun := fun ⟨a, b, c, e⟩ => ⟨c, e, a, b⟩
          invFun := fun ⟨c, e, a, b⟩ => ⟨a, b, c, e⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      trans ∑ q : Fin D × Fin D × Fin D × Fin D,
          g₀ q.1 * g₁ q.2.1 * (f₂ q.2.2.1 - g₂ q.2.2.1) * f₃ q.2.2.2 *
            M₁ q.2.1 q.1 * M₂ q.2.2.1 q.2.1 * M₃ q.2.2.2 q.2.2.1 * M₄ q.1 q.2.2.2
      · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_prod_type]
      · rw [← eq4.symm.sum_comp]
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => by simp only [eq4, Equiv.coe_fn_symm_mk]; ring
    rw [hrot2]
    exact (norm_rankOne_fourCycle_l2_pos0 hD _ f₃ g₀ g₁ hB₃ hB₀ hB₁ hf₃ hg₀ hg₁ M₃ M₄ M₁ M₂).trans_eq (by ring)
  have h3 : ‖S g₀ g₁ g₂ (fun e => f₃ e - g₃ e)‖ ≤
      B₀ * B₁ * B₂ * Real.sqrt ((D : ℝ)⁻¹ * ∑ e : Fin D, ‖f₃ e - g₃ e‖ ^ 2) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
    have hrot3 : S g₀ g₁ g₂ (fun e => f₃ e - g₃ e) =
        ((D : ℝ)⁻¹ : ℂ) * ∑ e : Fin D, ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
          (f₃ e - g₃ e) * g₀ a * g₁ b * g₂ c * M₄ a e * M₁ b a * M₂ c b * M₃ e c := by
      dsimp only [S]; congr 1
      let eq4 : (Fin D × Fin D × Fin D × Fin D) ≃ (Fin D × Fin D × Fin D × Fin D) :=
        { toFun := fun ⟨a, b, c, e⟩ => ⟨e, a, b, c⟩
          invFun := fun ⟨e, a, b, c⟩ => ⟨a, b, c, e⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      trans ∑ q : Fin D × Fin D × Fin D × Fin D,
          g₀ q.1 * g₁ q.2.1 * g₂ q.2.2.1 * (f₃ q.2.2.2 - g₃ q.2.2.2) *
            M₁ q.2.1 q.1 * M₂ q.2.2.1 q.2.1 * M₃ q.2.2.2 q.2.2.1 * M₄ q.1 q.2.2.2
      · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_prod_type]
      · rw [← eq4.symm.sum_comp]
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => by simp only [eq4, Equiv.coe_fn_symm_mk]; ring
    rw [hrot3]
    exact (norm_rankOne_fourCycle_l2_pos0 hD _ g₀ g₁ g₂ hB₀ hB₁ hB₂ hg₀ hg₁ hg₂ M₄ M₁ M₂ M₃).trans_eq (by ring)
  calc ‖S (fun a => f₀ a - g₀ a) f₁ f₂ f₃ + S g₀ (fun b => f₁ b - g₁ b) f₂ f₃ +
          S g₀ g₁ (fun c => f₂ c - g₂ c) f₃ + S g₀ g₁ g₂ (fun e => f₃ e - g₃ e)‖
      ≤ ‖S (fun a => f₀ a - g₀ a) f₁ f₂ f₃‖ + ‖S g₀ (fun b => f₁ b - g₁ b) f₂ f₃‖ +
          ‖S g₀ g₁ (fun c => f₂ c - g₂ c) f₃‖ + ‖S g₀ g₁ g₂ (fun e => f₃ e - g₃ e)‖ := by
        linarith [norm_add_le (S (fun a => f₀ a - g₀ a) f₁ f₂ f₃ + S g₀ (fun b => f₁ b - g₁ b) f₂ f₃ +
            S g₀ g₁ (fun c => f₂ c - g₂ c) f₃) (S g₀ g₁ g₂ (fun e => f₃ e - g₃ e)),
          norm_add_le (S (fun a => f₀ a - g₀ a) f₁ f₂ f₃ + S g₀ (fun b => f₁ b - g₁ b) f₂ f₃)
            (S g₀ g₁ (fun c => f₂ c - g₂ c) f₃),
          norm_add_le (S (fun a => f₀ a - g₀ a) f₁ f₂ f₃) (S g₀ (fun b => f₁ b - g₁ b) f₂ f₃)]
    _ ≤ _ := by linarith

/-- **Zero-`D`-Loss Worst-Case Ceiling AND Universal `ℓ²` Lipschitz Comparison for `rawFourCycleObs4`:**
for every `lam > 0` and `s : ℕ`, there exist explicit constants `C_raw, C_lip > 0` depending ONLY
on `lam` such that for EVERY `D > 0`, `h : ℕ`, `M₁, M₂, M₃, M₄ : Matrix (Fin D) (Fin D) ℂ`, and
wall-ordered `X, Y : Fin D → ℝ` (`order lam X`, `order lam Y`):
1. `‖rawFourCycleObs4 lam X s h M₁ M₂ M₃ M₄‖ ≤ C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖`;
2. `‖rawFourCycleObs4 lam X s h M₁ M₂ M₃ M₄ - rawFourCycleObs4 lam Y s h M₁ M₂ M₃ M₄‖ ≤`
   `  C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |X p - Y p| ^ 2) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖`. -/
theorem rawFourCycleObs4_wall_bounds {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_raw C_lip : ℝ, 0 < C_raw ∧ 0 < C_lip ∧
      (∀ {D : ℕ} (_hD : 0 < D) (h : ℕ) {X : Fin D → ℝ}, order lam X →
        ∀ M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ,
          ‖rawFourCycleObs4 lam X s h M₁ M₂ M₃ M₄‖ ≤
            C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) ∧
      (∀ {D : ℕ} (_hD : 0 < D) (h : ℕ) {X Y : Fin D → ℝ}, order lam X → order lam Y →
        ∀ M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ,
          ‖rawFourCycleObs4 lam X s h M₁ M₂ M₃ M₄ - rawFourCycleObs4 lam Y s h M₁ M₂ M₃ M₄‖ ≤
            C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) *
              Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |X p - Y p| ^ 2) *
              ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by
  obtain ⟨hsup, hlip, hhas⟩ := nativeGKernel_wall_separated hl
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  have ha_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hP_pos : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  let K_sup : ℝ := ∑' p : WallIdx, wallGCoeff hl p * wallGBd lam p ^ 2
  let K_lip : ℝ := ∑' p : WallIdx, wallGCoeff hl p * wallGLip lam p * wallGBd lam p
  have hKsup_nn : 0 ≤ K_sup := tsum_nonneg fun p => mul_nonneg (wallGCoeff_nonneg hl p) (sq_nonneg _)
  have hKlip_nn : 0 ≤ K_lip := tsum_nonneg fun p => by
    have h1 := wallGCoeff_nonneg hl p
    have h2 : 0 ≤ wallGLip lam p := wallGLip_nonneg hl p
    have h3 : 0 ≤ wallGBd lam p := wallGBd_nonneg lam p
    positivity
  let L_e : ℝ := (bohrRawRadius lam * (canonicalHeatPochhammer lam) ^ 3)⁻¹
  have hLe_pos : 0 < L_e := by dsimp only [L_e]; positivity
  let C_raw : ℝ := K_sup ^ 4 * qHermiteConst lam ^ 4 + 1
  let C_lip : ℝ := 4 * (2 * K_lip * K_sup ^ 3 * qHermiteConst lam ^ 4 + K_sup ^ 4 * L_e * qHermiteConst lam ^ 3) + 1
  -- Shared 4-fold product expansion of `rawFourCycleCoord4`:
  have hcoord_hasSum : ∀ {D h : ℕ} (X : Fin D → ℝ), order lam X →
      ∀ (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) (m : HeadIdx4 h),
      HasSum (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
          ((wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2 : ℝ) : ℂ) *
          (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
            ((wallGFun lam q.1 (X a) * wallGFun lam q.2.2.2 (X a) * orthoQHermite lam (m.val 0) (X a) : ℝ) : ℂ) *
            ((wallGFun lam q.1 (X b) * wallGFun lam q.2.1 (X b) * orthoQHermite lam (m.val 1) (X b) : ℝ) : ℂ) *
            ((wallGFun lam q.2.1 (X c) * wallGFun lam q.2.2.1 (X c) * orthoQHermite lam (m.val 2) (X c) : ℝ) : ℂ) *
            ((wallGFun lam q.2.2.1 (X e) * wallGFun lam q.2.2.2 (X e) * orthoQHermite lam (m.val 3) (X e) : ℝ) : ℂ) *
            M₁ b a * M₂ c b * M₃ e c * M₄ a e))
        (rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄ m) := fun {D h} X hX M₁ M₂ M₃ M₄ m => by
    have hpt : ∀ a b c e : Fin D,
        HasSum (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
            ((wallGCoeff hl q.1 * wallGFun lam q.1 (X a) * wallGFun lam q.1 (X b) : ℝ) : ℂ) *
            ((wallGCoeff hl q.2.1 * wallGFun lam q.2.1 (X b) * wallGFun lam q.2.1 (X c) : ℝ) : ℂ) *
            ((wallGCoeff hl q.2.2.1 * wallGFun lam q.2.2.1 (X c) * wallGFun lam q.2.2.1 (X e) : ℝ) : ℂ) *
            ((wallGCoeff hl q.2.2.2 * wallGFun lam q.2.2.2 (X e) * wallGFun lam q.2.2.2 (X a) : ℝ) : ℂ) *
            ((orthoBasis4 lam m.val ![X a, X b, X c, X e] : ℝ) : ℂ) * M₁ b a * M₂ c b * M₃ e c * M₄ a e)
          (rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) := fun a b c e => by
      have hhas_abs : ∀ u v : Fin D,
          HasSum (fun p : WallIdx => ((wallGCoeff hl p * wallGFun lam p (X u) * wallGFun lam p (X v) : ℝ) : ℂ))
            ((nativeGKernel lam (X u) (X v) : ℝ) : ℂ) ∧
          Summable (fun p : WallIdx => ‖((wallGCoeff hl p * wallGFun lam p (X u) * wallGFun lam p (X v) : ℝ) : ℂ)‖) := fun u v => by
        refine ⟨Complex.ofRealCLM.hasSum (hhas (X u) (X v) (hX u) (hX v)), ?_⟩
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hsup
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wallGCoeff_nonneg hl p)]
        calc wallGCoeff hl p * |wallGFun lam p (X u)| * |wallGFun lam p (X v)|
            ≤ wallGCoeff hl p * wallGBd lam p * wallGBd lam p := by
              have h1 := wallGFun_abs_le hl p (hX u); have h2 := wallGFun_abs_le hl p (hX v)
              have hc := wallGCoeff_nonneg hl p; have hbd := wallGBd_nonneg lam p; gcongr
          _ = wallGCoeff hl p * wallGBd lam p ^ 2 := by ring
      have hmul_hs : ∀ {α β : Type} {f : α → ℂ} {g : β → ℂ} {a b : ℂ},
          HasSum f a → HasSum g b → Summable (fun x => ‖f x‖) → Summable (fun y => ‖g y‖) →
          HasSum (fun p : α × β => f p.1 * g p.2) (a * b) := fun {α β f g a b} hf hg hfn hgn => by
        have hpn : Summable (fun p : α × β => ‖f p.1 * g p.2‖) := by
          simpa only [norm_mul] using hfn.mul_of_nonneg hgn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have heq := tsum_mul_tsum_of_summable_norm hfn hgn
        rw [hf.tsum_eq, hg.tsum_eq] at heq
        exact heq ▸ hpn.of_norm.hasSum
      have h12 := hmul_hs (hhas_abs a b).1 (hhas_abs b c).1 (hhas_abs a b).2 (hhas_abs b c).2
      have h34 := hmul_hs (hhas_abs c e).1 (hhas_abs e a).1 (hhas_abs c e).2 (hhas_abs e a).2
      have h12_n : Summable (fun q : WallIdx × WallIdx => ‖((wallGCoeff hl q.1 * wallGFun lam q.1 (X a) * wallGFun lam q.1 (X b) : ℝ) : ℂ) *
          ((wallGCoeff hl q.2 * wallGFun lam q.2 (X b) * wallGFun lam q.2 (X c) : ℝ) : ℂ)‖) := by
        simpa [norm_mul] using (hhas_abs a b).2.mul_of_nonneg (hhas_abs b c).2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have h34_n : Summable (fun q : WallIdx × WallIdx => ‖((wallGCoeff hl q.1 * wallGFun lam q.1 (X c) * wallGFun lam q.1 (X e) : ℝ) : ℂ) *
          ((wallGCoeff hl q.2 * wallGFun lam q.2 (X e) * wallGFun lam q.2 (X a) : ℝ) : ℂ)‖) := by
        simpa [norm_mul] using (hhas_abs c e).2.mul_of_nonneg (hhas_abs e a).2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have h1234 := hmul_hs h12 h34 h12_n h34_n
      let eq4 : (WallIdx × WallIdx × WallIdx × WallIdx) ≃ ((WallIdx × WallIdx) × (WallIdx × WallIdx)) :=
        { toFun := fun ⟨p1, p2, p3, p4⟩ => ((p1, p2), (p3, p4))
          invFun := fun ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ => (p1, p2, p3, p4)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h4' := (eq4.hasSum_iff).mpr h1234
      have hprof : rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e =
          ((nativeGKernel lam (X a) (X b) : ℝ) : ℂ) * ((nativeGKernel lam (X b) (X c) : ℝ) : ℂ) *
          (((nativeGKernel lam (X c) (X e) : ℝ) : ℂ) * ((nativeGKernel lam (X e) (X a) : ℝ) : ℂ)) *
          ((orthoBasis4 lam m.val ![X a, X b, X c, X e] : ℝ) : ℂ) := by
        unfold rawProfileTensor physicalEdgeTensor profileVal
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hprof]
      have hmul := h4'.mul_right (((orthoBasis4 lam m.val ![X a, X b, X c, X e] : ℝ) : ℂ) * M₁ b a * M₂ c b * M₃ e c * M₄ a e)
      refine (hmul.congr_fun fun q => by simp only [Function.comp_apply, eq4, Equiv.coe_fn_mk]; ring).trans_eq (by ring)
    have hsum := (hasSum_sum (s := Finset.univ) fun (a : Fin D) _ =>
      hasSum_sum (s := Finset.univ) fun (b : Fin D) _ =>
      hasSum_sum (s := Finset.univ) fun (c : Fin D) _ =>
      hasSum_sum (s := Finset.univ) fun (e : Fin D) _ => hpt a b c e).mul_left ((D : ℝ)⁻¹ : ℂ)
    refine hsum.congr_fun fun q => ?_
    rw [mul_left_comm]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    simp only [orthoBasis4, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul]
    ring
  -- Helper: pass from coordinate bound to `HsHead s h` norm bound via `norm_hermCyclicProj` + cardinality `≤ (h+1)^4`:
  have hhs_from_coord : ∀ {h : ℕ} (f : HeadIdx4 h → ℂ) {B : ℝ}, 0 ≤ B →
      (∀ m : HeadIdx4 h, ‖f m‖ ≤ B) →
      hsNorm s (hermCyclicProj h f) ≤ ((h : ℝ) + 1) ^ (4 * s + 4) * B := fun {h} f {B} hB hf => by
    refine (hsNorm_hermCyclicProj_le s h f).trans ?_
    have hle_h : ∀ (m : HeadIdx4 h) (i : Fin 4), m.val i ≤ h := fun m i =>
      le_trans (Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
    have hstd : ∀ m : HeadIdx4 h, stdWeight s m.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun m => by
      unfold stdWeight
      calc ∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ s
          ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity)
            fun i _ => pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (hle_h m i) 1) s
        _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    have hcard : ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
      let emb : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun m i => ⟨m.val i, Nat.lt_succ_of_le (hle_h m i)⟩
      have hinj : Function.Injective emb := fun a b hab => Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))
      exact_mod_cast (Fintype.card_le_of_injective emb hinj).trans_eq (by simp)
    unfold hsNorm hsNormSq
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc ∑ m : HeadIdx4 h, stdWeight s m.val ^ 2 * ‖f m‖ ^ 2
        ≤ ∑ _m : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s) * B) ^ 2 := Finset.sum_le_sum fun m _ => by
          have hstd_nn : 0 ≤ stdWeight s m.val := Finset.prod_nonneg fun _ _ => by positivity
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hstd m) (hf m) (norm_nonneg _) (by positivity)) 2
      _ = ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) * (((h : ℝ) + 1) ^ (4 * s) * B) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((h : ℝ) + 1) ^ 4 * (((h : ℝ) + 1) ^ (4 * s) * B) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ ≤ ((h : ℝ) + 1) ^ 8 * (((h : ℝ) + 1) ^ (4 * s) * B) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by decide)) (sq_nonneg _)
      _ = (((h : ℝ) + 1) ^ (4 * s + 4) * B) ^ 2 := by ring
  -- Summability of 4-fold `wallGCoeff * wallGBd^2` product:
  have hsup4 : Summable (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
        (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
        (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) ∧
      (∑' q : WallIdx × WallIdx × WallIdx × WallIdx,
        (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
        (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) = K_sup ^ 4 := by
    have hnn : ∀ p : WallIdx, 0 ≤ wallGCoeff hl p * wallGBd lam p ^ 2 := fun p => mul_nonneg (wallGCoeff_nonneg hl p) (sq_nonneg _)
    have h2 := hsup.mul_of_nonneg hsup hnn hnn
    have h3 := hsup.mul_of_nonneg h2 hnn (fun q => mul_nonneg (hnn q.1) (hnn q.2))
    have h4 := hsup.mul_of_nonneg h3 hnn (fun q => mul_nonneg (hnn q.1) (mul_nonneg (hnn q.2.1) (hnn q.2.2)))
    refine ⟨h4.congr fun q => by ring, ?_⟩
    have hrew : (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
        (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
        (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) =
        fun q => (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * ((wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
          ((wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2))) := funext fun _ => by ring
    rw [hrew, h4.tsum_prod]
    simp_rw [tsum_mul_left, h3.tsum_prod, tsum_mul_left, h2.tsum_prod, tsum_mul_left, tsum_mul_right]
    ring
  refine ⟨C_raw, C_lip, by dsimp only [C_raw]; positivity, by dsimp only [C_lip]; positivity, ?_, ?_⟩
  -- Part 1: Worst-case ceiling on `order lam X`:
  · intro D hD h X hX M₁ M₂ M₃ M₄
    have hcoord : ∀ m : HeadIdx4 h,
        ‖rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄ m‖ ≤
          K_sup ^ 4 * qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 4 * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := fun m => by
      have hmi : ∀ i : Fin 4, ((m.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun i => by
        have hi : m.val i ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
        exact_mod_cast Nat.add_le_add_right hi 1
      have hhs := hcoord_hasSum X hX M₁ M₂ M₃ M₄ m
      rw [← hhs.tsum_eq]
      let Mterm := qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 4 * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖
      have hbd : ∀ q : WallIdx × WallIdx × WallIdx × WallIdx,
          ‖((wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2 : ℝ) : ℂ) *
            (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
              ((wallGFun lam q.1 (X a) * wallGFun lam q.2.2.2 (X a) * orthoQHermite lam (m.val 0) (X a) : ℝ) : ℂ) *
              ((wallGFun lam q.1 (X b) * wallGFun lam q.2.1 (X b) * orthoQHermite lam (m.val 1) (X b) : ℝ) : ℂ) *
              ((wallGFun lam q.2.1 (X c) * wallGFun lam q.2.2.1 (X c) * orthoQHermite lam (m.val 2) (X c) : ℝ) : ℂ) *
              ((wallGFun lam q.2.2.1 (X e) * wallGFun lam q.2.2.2 (X e) * orthoQHermite lam (m.val 3) (X e) : ℝ) : ℂ) *
              M₁ b a * M₂ c b * M₃ e c * M₄ a e)‖ ≤
          ((wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
           (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) * Mterm := fun q => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
          have := wallGCoeff_nonneg hl q.1; have := wallGCoeff_nonneg hl q.2.1
          have := wallGCoeff_nonneg hl q.2.2.1; have := wallGCoeff_nonneg hl q.2.2.2; positivity)]
        have hfb : ∀ (p₁ p₂ : WallIdx) (i : Fin 4) (u : Fin D),
            ‖((wallGFun lam p₁ (X u) * wallGFun lam p₂ (X u) * orthoQHermite lam (m.val i) (X u) : ℝ) : ℂ)‖ ≤
              wallGBd lam p₁ * wallGBd lam p₂ * (qHermiteConst lam * ((h : ℝ) + 1)) := fun p₁ p₂ i u => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 := wallGFun_abs_le hl p₁ (hX u)
          have h2 := wallGFun_abs_le hl p₂ (hX u)
          have h3 := (orthoQHermite_abs_le_all hl (m.val i) (X u)).trans (mul_le_mul_of_nonneg_left (hmi i) hBq.le)
          have hbd1 := wallGBd_nonneg lam p₁; have hbd2 := wallGBd_nonneg lam p₂
          gcongr
        have hrc := norm_rankOne_fourCycle_le hD _ _ _ _
          (by have := Finset.prod_nonneg (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => pow_nonneg (zero_le_one.trans (wallChebR_ge_one lam)) (q.1.2 i + 1));
              have := Finset.prod_nonneg (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => pow_nonneg (zero_le_one.trans (wallChebR_ge_one lam)) (q.2.2.2.2 i + 1));
              unfold wallGBd; positivity)
          (by unfold wallGBd; exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity)
                (Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity)) (by positivity))
          (by unfold wallGBd; exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity)
                (Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity)) (by positivity))
          (by unfold wallGBd; exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity)
                (Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity)) (by positivity))
          (hfb q.1 q.2.2.2 0) (hfb q.1 q.2.1 1) (hfb q.2.1 q.2.2.1 2) (hfb q.2.2.1 q.2.2.2 3) M₁ M₂ M₃ M₄
        exact (mul_le_mul_of_nonneg_left hrc (by
          have := wallGCoeff_nonneg hl q.1; have := wallGCoeff_nonneg hl q.2.1
          have := wallGCoeff_nonneg hl q.2.2.1; have := wallGCoeff_nonneg hl q.2.2.2; positivity)).trans_eq
          (by dsimp only [Mterm]; ring)
      have hmaj := hsup4.1.mul_right Mterm
      calc ‖∑' q, _‖ ≤ ∑' q, ‖_‖ := norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd)
        _ ≤ ∑' q, _ * Mterm := Summable.tsum_le_tsum hbd (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd) hmaj
        _ = K_sup ^ 4 * Mterm := by rw [tsum_mul_right, hsup4.2]
        _ = _ := by dsimp only [Mterm]; ring
    have hnorm := hhs_from_coord (rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄) (by positivity) hcoord
    change hsNorm s (hermCyclicProj h (rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄)) ≤ _
    refine hnorm.trans ?_
    have h1 : K_sup ^ 4 * qHermiteConst lam ^ 4 ≤ C_raw := by dsimp only [C_raw]; linarith
    have hrew : ((h : ℝ) + 1) ^ (4 * s + 4) * (K_sup ^ 4 * qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 4 * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) =
        (K_sup ^ 4 * qHermiteConst lam ^ 4) * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
      rw [show 4 * s + 8 = (4 * s + 4) + 4 by omega, pow_add]; ring
    rw [hrew]; gcongr
  -- Part 2: Universal `ℓ²` Lipschitz comparison on `order lam X ∧ order lam Y`:
  · intro D hD h X Y hX hY M₁ M₂ M₃ M₄
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    let dXY : ℝ := Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |X p - Y p| ^ 2)
    have hdXY_nn : 0 ≤ dXY := Real.sqrt_nonneg _
    -- Summability of 4-fold product with one Lipschitz factor:
    have hlip_prod : ∀ (i : Fin 4),
        Summable (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
          (if i = 0 then wallGCoeff hl q.1 * wallGLip lam q.1 * wallGBd lam q.1 else wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) *
          (if i = 1 then wallGCoeff hl q.2.1 * wallGLip lam q.2.1 * wallGBd lam q.2.1 else wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
          (if i = 2 then wallGCoeff hl q.2.2.1 * wallGLip lam q.2.2.1 * wallGBd lam q.2.2.1 else wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) *
          (if i = 3 then wallGCoeff hl q.2.2.2 * wallGLip lam q.2.2.2 * wallGBd lam q.2.2.2 else wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) ∧
        (∑' q : WallIdx × WallIdx × WallIdx × WallIdx,
          (if i = 0 then wallGCoeff hl q.1 * wallGLip lam q.1 * wallGBd lam q.1 else wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) *
          (if i = 1 then wallGCoeff hl q.2.1 * wallGLip lam q.2.1 * wallGBd lam q.2.1 else wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
          (if i = 2 then wallGCoeff hl q.2.2.1 * wallGLip lam q.2.2.1 * wallGBd lam q.2.2.1 else wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) *
          (if i = 3 then wallGCoeff hl q.2.2.2 * wallGLip lam q.2.2.2 * wallGBd lam q.2.2.2 else wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) =
          K_lip * K_sup ^ 3 := fun i => by
      have hnnS : ∀ p : WallIdx, 0 ≤ wallGCoeff hl p * wallGBd lam p ^ 2 := fun p => mul_nonneg (wallGCoeff_nonneg hl p) (sq_nonneg _)
      have hnnL : ∀ p : WallIdx, 0 ≤ wallGCoeff hl p * wallGLip lam p * wallGBd lam p := fun p => by
        have h1 := wallGCoeff_nonneg hl p
        have h2 : 0 ≤ wallGLip lam p := mul_nonneg (inv_nonneg.mpr ha_pos.le)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity))
        have h3 : 0 ≤ wallGBd lam p := Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity
        positivity
      have hmul4 : ∀ (f1 f2 f3 f4 : WallIdx → ℝ),
          (∀ p, 0 ≤ f1 p) → (∀ p, 0 ≤ f2 p) → (∀ p, 0 ≤ f3 p) → (∀ p, 0 ≤ f4 p) →
          Summable f1 → Summable f2 → Summable f3 → Summable f4 →
          Summable (fun q : WallIdx × WallIdx × WallIdx × WallIdx => f1 q.1 * f2 q.2.1 * f3 q.2.2.1 * f4 q.2.2.2) ∧
          (∑' q : WallIdx × WallIdx × WallIdx × WallIdx, f1 q.1 * f2 q.2.1 * f3 q.2.2.1 * f4 q.2.2.2) =
            (∑' p, f1 p) * (∑' p, f2 p) * (∑' p, f3 p) * (∑' p, f4 p) := fun f1 f2 f3 f4 hn1 hn2 hn3 hn4 hs1 hs2 hs3 hs4 => by
        have h34 := hs3.mul_of_nonneg hs4 hn3 hn4
        have h234 := hs2.mul_of_nonneg h34 hn2 (fun q => mul_nonneg (hn3 q.1) (hn4 q.2))
        have h1234 := hs1.mul_of_nonneg h234 hn1 (fun q => mul_nonneg (hn2 q.1) (mul_nonneg (hn3 q.2.1) (hn4 q.2.2)))
        refine ⟨h1234.congr fun q => by ring, ?_⟩
        have hr : (fun q : WallIdx × WallIdx × WallIdx × WallIdx => f1 q.1 * f2 q.2.1 * f3 q.2.2.1 * f4 q.2.2.2) =
            fun q => f1 q.1 * (f2 q.2.1 * (f3 q.2.2.1 * f4 q.2.2.2)) := funext fun _ => by ring
        rw [hr, h1234.tsum_prod]; simp_rw [tsum_mul_left, h234.tsum_prod, tsum_mul_left, h34.tsum_prod, tsum_mul_left, tsum_mul_right]; ring
      fin_cases i
      · simpa [K_lip, K_sup, pow_succ, mul_assoc] using (hmul4 _ _ _ _ hnnL hnnS hnnS hnnS hlip hsup hsup hsup).imp id (fun h => h.trans (by ring))
      · simpa [K_lip, K_sup, pow_succ, mul_assoc] using (hmul4 _ _ _ _ hnnS hnnL hnnS hnnS hsup hlip hsup hsup).imp id (fun h => h.trans (by ring))
      · simpa [K_lip, K_sup, pow_succ, mul_assoc] using (hmul4 _ _ _ _ hnnS hnnS hnnL hnnS hsup hsup hlip hsup).imp id (fun h => h.trans (by ring))
      · simpa [K_lip, K_sup, pow_succ, mul_assoc] using (hmul4 _ _ _ _ hnnS hnnS hnnS hnnL hsup hsup hsup hlip).imp id (fun h => h.trans (by ring))
    have hcoord_diff : ∀ m : HeadIdx4 h,
        ‖rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄ m - rawFourCycleCoord4 lam Y M₁ M₂ M₃ M₄ m‖ ≤
          4 * (2 * K_lip * K_sup ^ 3 * qHermiteConst lam ^ 4 + K_sup ^ 4 * L_e * qHermiteConst lam ^ 3) *
            ((h : ℝ) + 1) ^ 7 * dXY * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := fun m => by
      have hmi : ∀ i : Fin 4, ((m.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun i => by
        have hi : m.val i ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
        exact_mod_cast Nat.add_le_add_right hi 1
      have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
      have hdiff_hs := (hcoord_hasSum X hX M₁ M₂ M₃ M₄ m).sub (hcoord_hasSum Y hY M₁ M₂ M₃ M₄ m)
      rw [← hdiff_hs.tsum_eq]
      -- Vertex Lipschitz bound for `u_p1(x) * u_p2(x) * e_n(x)`:
      have hv_lip : ∀ (p₁ p₂ : WallIdx) (i : Fin 4) (u : Fin D),
          ‖((wallGFun lam p₁ (X u) * wallGFun lam p₂ (X u) * orthoQHermite lam (m.val i) (X u) : ℝ) : ℂ) -
            ((wallGFun lam p₁ (Y u) * wallGFun lam p₂ (Y u) * orthoQHermite lam (m.val i) (Y u) : ℝ) : ℂ)‖ ≤
          ((wallGLip lam p₁ * wallGBd lam p₂ + wallGBd lam p₁ * wallGLip lam p₂) * (qHermiteConst lam * ((h : ℝ) + 1)) +
            wallGBd lam p₁ * wallGBd lam p₂ * (L_e * ((h : ℝ) + 1) ^ 3)) * |X u - Y u| := fun p₁ p₂ i u => by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hsp : wallGFun lam p₁ (X u) * wallGFun lam p₂ (X u) * orthoQHermite lam (m.val i) (X u) -
            wallGFun lam p₁ (Y u) * wallGFun lam p₂ (Y u) * orthoQHermite lam (m.val i) (Y u) =
            (wallGFun lam p₁ (X u) - wallGFun lam p₁ (Y u)) * wallGFun lam p₂ (X u) * orthoQHermite lam (m.val i) (X u) +
            wallGFun lam p₁ (Y u) * (wallGFun lam p₂ (X u) - wallGFun lam p₂ (Y u)) * orthoQHermite lam (m.val i) (X u) +
            wallGFun lam p₁ (Y u) * wallGFun lam p₂ (Y u) * (orthoQHermite lam (m.val i) (X u) - orthoQHermite lam (m.val i) (Y u)) := by ring
        rw [hsp]
        have h1 := wallGFun_abs_le hl p₁ (hY u)
        have h2 := wallGFun_abs_le hl p₂ (hX u)
        have h2' := wallGFun_abs_le hl p₂ (hY u)
        have hL1 := wallGFun_lipschitz hl p₁ (hX u) (hY u)
        have hL2 := wallGFun_lipschitz hl p₂ (hX u) (hY u)
        have hbd1_nn := wallGBd_nonneg lam p₁
        have hbd2_nn := wallGBd_nonneg lam p₂
        have hlip1_nn := wallGLip_nonneg hl p₁
        have hlip2_nn := wallGLip_nonneg hl p₂
        have heX := (orthoQHermite_abs_le_all hl (m.val i) (X u)).trans (mul_le_mul_of_nonneg_left (hmi i) hBq.le)
        have hLe := (orthoQHermite_lipschitz_all hl (m.val i) (X u) (Y u)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hmi i) 3) hLe_pos.le) (abs_nonneg _))
        have ht1 : |(wallGFun lam p₁ (X u) - wallGFun lam p₁ (Y u)) * wallGFun lam p₂ (X u) * orthoQHermite lam (m.val i) (X u)| ≤
            wallGLip lam p₁ * wallGBd lam p₂ * (qHermiteConst lam * ((h : ℝ) + 1)) * |X u - Y u| := by
          rw [abs_mul, abs_mul]
          calc |wallGFun lam p₁ (X u) - wallGFun lam p₁ (Y u)| * |wallGFun lam p₂ (X u)| * |orthoQHermite lam (m.val i) (X u)|
              ≤ (wallGLip lam p₁ * |X u - Y u|) * wallGBd lam p₂ * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
            _ = _ := by ring
        have ht2 : |wallGFun lam p₁ (Y u) * (wallGFun lam p₂ (X u) - wallGFun lam p₂ (Y u)) * orthoQHermite lam (m.val i) (X u)| ≤
            wallGBd lam p₁ * wallGLip lam p₂ * (qHermiteConst lam * ((h : ℝ) + 1)) * |X u - Y u| := by
          rw [abs_mul, abs_mul]
          calc |wallGFun lam p₁ (Y u)| * |wallGFun lam p₂ (X u) - wallGFun lam p₂ (Y u)| * |orthoQHermite lam (m.val i) (X u)|
              ≤ wallGBd lam p₁ * (wallGLip lam p₂ * |X u - Y u|) * (qHermiteConst lam * ((h : ℝ) + 1)) := by gcongr
            _ = _ := by ring
        have ht3 : |wallGFun lam p₁ (Y u) * wallGFun lam p₂ (Y u) * (orthoQHermite lam (m.val i) (X u) - orthoQHermite lam (m.val i) (Y u))| ≤
            wallGBd lam p₁ * wallGBd lam p₂ * (L_e * ((h : ℝ) + 1) ^ 3) * |X u - Y u| := by
          rw [abs_mul, abs_mul]
          calc |wallGFun lam p₁ (Y u)| * |wallGFun lam p₂ (Y u)| * |orthoQHermite lam (m.val i) (X u) - orthoQHermite lam (m.val i) (Y u)|
              ≤ wallGBd lam p₁ * wallGBd lam p₂ * (((h : ℝ) + 1) ^ 3 * L_e * |X u - Y u|) := by gcongr
            _ = _ := by ring
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        linarith
      let maj (q : WallIdx × WallIdx × WallIdx × WallIdx) : ℝ :=
        (2 * (wallGCoeff hl q.1 * wallGLip lam q.1 * wallGBd lam q.1 * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
              (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2) +
              (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGLip lam q.2.1 * wallGBd lam q.2.1) *
              (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2) +
              (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
              (wallGCoeff hl q.2.2.1 * wallGLip lam q.2.2.1 * wallGBd lam q.2.2.1) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2) +
              (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
              (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGLip lam q.2.2.2 * wallGBd lam q.2.2.2)) *
              qHermiteConst lam ^ 4 +
          4 * ((wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
               (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) *
              (L_e * qHermiteConst lam ^ 3)) *
        (((h : ℝ) + 1) ^ 7 * dXY * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖)
      have hmaj_sum : Summable maj := by
        have h0 := (hlip_prod 0).1; have h1 := (hlip_prod 1).1
        have h2 := (hlip_prod 2).1; have h3 := (hlip_prod 3).1
        simp only [↓reduceIte, Fin.reduceEq] at h0 h1 h2 h3
        exact (((((h0.add h1).add h2).add h3).mul_left 2 |>.mul_right (qHermiteConst lam ^ 4)).add
          ((hsup4.1.mul_left 4).mul_right (L_e * qHermiteConst lam ^ 3))).mul_right _
      have hmaj_tsum : (∑' q, maj q) =
          4 * (2 * K_lip * K_sup ^ 3 * qHermiteConst lam ^ 4 + K_sup ^ 4 * L_e * qHermiteConst lam ^ 3) *
            ((h : ℝ) + 1) ^ 7 * dXY * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
        have h0 := hlip_prod 0; have h1 := hlip_prod 1; have h2 := hlip_prod 2; have h3 := hlip_prod 3
        simp only [↓reduceIte, Fin.reduceEq] at h0 h1 h2 h3
        dsimp only [maj]
        rw [tsum_mul_right, Summable.tsum_add
          (((((h0.1.add h1.1).add h2.1).add h3.1).mul_left 2).mul_right _)
          ((hsup4.1.mul_left 4).mul_right _),
          tsum_mul_right, tsum_mul_left, tsum_mul_right, tsum_mul_left, hsup4.2,
          Summable.tsum_add ((h0.1.add h1.1).add h2.1) h3.1,
          Summable.tsum_add (h0.1.add h1.1) h2.1,
          Summable.tsum_add h0.1 h1.1, h0.2, h1.2, h2.2, h3.2]
        ring
      have hbd_q : ∀ q : WallIdx × WallIdx × WallIdx × WallIdx,
          ‖((wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2 : ℝ) : ℂ) *
            (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
              ((wallGFun lam q.1 (X a) * wallGFun lam q.2.2.2 (X a) * orthoQHermite lam (m.val 0) (X a) : ℝ) : ℂ) *
              ((wallGFun lam q.1 (X b) * wallGFun lam q.2.1 (X b) * orthoQHermite lam (m.val 1) (X b) : ℝ) : ℂ) *
              ((wallGFun lam q.2.1 (X c) * wallGFun lam q.2.2.1 (X c) * orthoQHermite lam (m.val 2) (X c) : ℝ) : ℂ) *
              ((wallGFun lam q.2.2.1 (X e) * wallGFun lam q.2.2.2 (X e) * orthoQHermite lam (m.val 3) (X e) : ℝ) : ℂ) *
              M₁ b a * M₂ c b * M₃ e c * M₄ a e) -
            ((wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2 : ℝ) : ℂ) *
            (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
              ((wallGFun lam q.1 (Y a) * wallGFun lam q.2.2.2 (Y a) * orthoQHermite lam (m.val 0) (Y a) : ℝ) : ℂ) *
              ((wallGFun lam q.1 (Y b) * wallGFun lam q.2.1 (Y b) * orthoQHermite lam (m.val 1) (Y b) : ℝ) : ℂ) *
              ((wallGFun lam q.2.1 (Y c) * wallGFun lam q.2.2.1 (Y c) * orthoQHermite lam (m.val 2) (Y c) : ℝ) : ℂ) *
              ((wallGFun lam q.2.2.1 (Y e) * wallGFun lam q.2.2.2 (Y e) * orthoQHermite lam (m.val 3) (Y e) : ℝ) : ℂ) *
              M₁ b a * M₂ c b * M₃ e c * M₄ a e)‖ ≤ maj q := fun q => by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
          have := wallGCoeff_nonneg hl q.1; have := wallGCoeff_nonneg hl q.2.1
          have := wallGCoeff_nonneg hl q.2.2.1; have := wallGCoeff_nonneg hl q.2.2.2; positivity)]
        have hsub_s : ∀ (f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : Fin D → ℂ),
            ((D : ℝ)⁻¹ : ℂ) * (∑ a, ∑ b, ∑ c, ∑ e, f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) -
            ((D : ℝ)⁻¹ : ℂ) * (∑ a, ∑ b, ∑ c, ∑ e, g₀ a * g₁ b * g₂ c * g₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
            ((D : ℝ)⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ e, (f₀ a * f₁ b * f₂ c * f₃ e - g₀ a * g₁ b * g₂ c * g₃ e) * M₁ b a * M₂ c b * M₃ e c * M₄ a e := by
          intro f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃; rw [← mul_sub]; congr 1
          simp only [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
        rw [hsub_s]
        have hgb_nn : ∀ p : WallIdx, 0 ≤ wallGBd lam p := fun p =>
          Finset.prod_nonneg fun _ _ => by have := wallChebR_ge_one lam; positivity
        have hfb : ∀ (Z : Fin D → ℝ), order lam Z → ∀ (p₁ p₂ : WallIdx) (i : Fin 4) (u : Fin D),
            ‖((wallGFun lam p₁ (Z u) * wallGFun lam p₂ (Z u) * orthoQHermite lam (m.val i) (Z u) : ℝ) : ℂ)‖ ≤
              wallGBd lam p₁ * wallGBd lam p₂ * (qHermiteConst lam * ((h : ℝ) + 1)) := fun Z hZ p₁ p₂ i u => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 := wallGFun_abs_le hl p₁ (hZ u); have h2 := wallGFun_abs_le hl p₂ (hZ u)
          have h3 := (orthoQHermite_abs_le_all hl (m.val i) (Z u)).trans (mul_le_mul_of_nonneg_left (hmi i) hBq.le)
          have := hgb_nn p₁; have := hgb_nn p₂
          gcongr
        have hl2_v : ∀ (p₁ p₂ : WallIdx) (i : Fin 4),
            Real.sqrt ((D : ℝ)⁻¹ * ∑ u : Fin D,
              ‖((wallGFun lam p₁ (X u) * wallGFun lam p₂ (X u) * orthoQHermite lam (m.val i) (X u) : ℝ) : ℂ) -
               ((wallGFun lam p₁ (Y u) * wallGFun lam p₂ (Y u) * orthoQHermite lam (m.val i) (Y u) : ℝ) : ℂ)‖ ^ 2) ≤
            ((wallGLip lam p₁ * wallGBd lam p₂ + wallGBd lam p₁ * wallGLip lam p₂) * (qHermiteConst lam * ((h : ℝ) + 1)) +
              wallGBd lam p₁ * wallGBd lam p₂ * (L_e * ((h : ℝ) + 1) ^ 3)) * dXY := fun p₁ p₂ i => by
          let Lc := (wallGLip lam p₁ * wallGBd lam p₂ + wallGBd lam p₁ * wallGLip lam p₂) * (qHermiteConst lam * ((h : ℝ) + 1)) +
            wallGBd lam p₁ * wallGBd lam p₂ * (L_e * ((h : ℝ) + 1) ^ 3)
          have hLc_nn : 0 ≤ Lc := by
            have := hgb_nn p₁; have := hgb_nn p₂; have := wallGLip_nonneg hl p₁; have := wallGLip_nonneg hl p₂; positivity
          have hsq : (D : ℝ)⁻¹ * ∑ u : Fin D,
              ‖((wallGFun lam p₁ (X u) * wallGFun lam p₂ (X u) * orthoQHermite lam (m.val i) (X u) : ℝ) : ℂ) -
               ((wallGFun lam p₁ (Y u) * wallGFun lam p₂ (Y u) * orthoQHermite lam (m.val i) (Y u) : ℝ) : ℂ)‖ ^ 2 ≤
              Lc ^ 2 * ((D : ℝ)⁻¹ * ∑ u : Fin D, |X u - Y u| ^ 2) := by
            calc _ ≤ (D : ℝ)⁻¹ * ∑ u : Fin D, (Lc * |X u - Y u|) ^ 2 :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
                    pow_le_pow_left₀ (norm_nonneg _) (hv_lip p₁ p₂ i u) 2) (inv_nonneg.mpr hDpos.le)
              _ = Lc ^ 2 * ((D : ℝ)⁻¹ * ∑ u : Fin D, |X u - Y u| ^ 2) := by
                  simp_rw [mul_pow, ← Finset.mul_sum]; ring
          refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLc_nn]
        have hrc := norm_rankOne_fourCycle_sub_l2 hD _ _ _ _ _ _ _ _
          (by have := hgb_nn q.1; have := hgb_nn q.2.2.2; positivity)
          (by have := hgb_nn q.1; have := hgb_nn q.2.1; positivity)
          (by have := hgb_nn q.2.1; have := hgb_nn q.2.2.1; positivity)
          (by have := hgb_nn q.2.2.1; have := hgb_nn q.2.2.2; positivity)
          (hfb X hX q.1 q.2.2.2 0) (hfb X hX q.1 q.2.1 1) (hfb X hX q.2.1 q.2.2.1 2) (hfb X hX q.2.2.1 q.2.2.2 3)
          (hfb Y hY q.1 q.2.2.2 0) (hfb Y hY q.1 q.2.1 1) (hfb Y hY q.2.1 q.2.2.1 2) (hfb Y hY q.2.2.1 q.2.2.2 3)
          M₁ M₂ M₃ M₄
        have hl0 := hl2_v q.1 q.2.2.2 0; have hl1 := hl2_v q.1 q.2.1 1
        have hl2 := hl2_v q.2.1 q.2.2.1 2; have hl3 := hl2_v q.2.2.1 q.2.2.2 3
        have h4_le_7 : ((h : ℝ) + 1) ^ 4 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ h1h (by decide)
        have h6_le_7 : ((h : ℝ) + 1) ^ 6 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ h1h (by decide)
        have hB0_nn : 0 ≤ wallGBd lam q.1 * wallGBd lam q.2.2.2 * (qHermiteConst lam * ((h : ℝ) + 1)) := by
          have := hgb_nn q.1; have := hgb_nn q.2.2.2; positivity
        have hB1_nn : 0 ≤ wallGBd lam q.1 * wallGBd lam q.2.1 * (qHermiteConst lam * ((h : ℝ) + 1)) := by
          have := hgb_nn q.1; have := hgb_nn q.2.1; positivity
        have hB2_nn : 0 ≤ wallGBd lam q.2.1 * wallGBd lam q.2.2.1 * (qHermiteConst lam * ((h : ℝ) + 1)) := by
          have := hgb_nn q.2.1; have := hgb_nn q.2.2.1; positivity
        have hB3_nn : 0 ≤ wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 * (qHermiteConst lam * ((h : ℝ) + 1)) := by
          have := hgb_nn q.2.2.1; have := hgb_nn q.2.2.2; positivity
        have ha0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl0 hB1_nn) hB2_nn) hB3_nn
        have ha1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 hB0_nn) hB2_nn) hB3_nn
        have ha2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 (mul_nonneg hB0_nn hB1_nn)) hB3_nn
        have ha3 := mul_le_mul_of_nonneg_left hl3 (mul_nonneg (mul_nonneg hB0_nn hB1_nn) hB2_nn)
        have hsum4_eq :
            (((wallGLip lam q.1 * wallGBd lam q.2.2.2 + wallGBd lam q.1 * wallGLip lam q.2.2.2) * (qHermiteConst lam * ((h : ℝ) + 1)) +
                wallGBd lam q.1 * wallGBd lam q.2.2.2 * (L_e * ((h : ℝ) + 1) ^ 3)) * dXY *
              (wallGBd lam q.1 * wallGBd lam q.2.1 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (wallGBd lam q.2.1 * wallGBd lam q.2.2.1 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 * (qHermiteConst lam * ((h : ℝ) + 1))) +
            (wallGBd lam q.1 * wallGBd lam q.2.2.2 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (((wallGLip lam q.1 * wallGBd lam q.2.1 + wallGBd lam q.1 * wallGLip lam q.2.1) * (qHermiteConst lam * ((h : ℝ) + 1)) +
                wallGBd lam q.1 * wallGBd lam q.2.1 * (L_e * ((h : ℝ) + 1) ^ 3)) * dXY) *
              (wallGBd lam q.2.1 * wallGBd lam q.2.2.1 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 * (qHermiteConst lam * ((h : ℝ) + 1))) +
            (wallGBd lam q.1 * wallGBd lam q.2.2.2 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (wallGBd lam q.1 * wallGBd lam q.2.1 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (((wallGLip lam q.2.1 * wallGBd lam q.2.2.1 + wallGBd lam q.2.1 * wallGLip lam q.2.2.1) * (qHermiteConst lam * ((h : ℝ) + 1)) +
                wallGBd lam q.2.1 * wallGBd lam q.2.2.1 * (L_e * ((h : ℝ) + 1) ^ 3)) * dXY) *
              (wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 * (qHermiteConst lam * ((h : ℝ) + 1))) +
            (wallGBd lam q.1 * wallGBd lam q.2.2.2 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (wallGBd lam q.1 * wallGBd lam q.2.1 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (wallGBd lam q.2.1 * wallGBd lam q.2.2.1 * (qHermiteConst lam * ((h : ℝ) + 1))) *
              (((wallGLip lam q.2.2.1 * wallGBd lam q.2.2.2 + wallGBd lam q.2.2.1 * wallGLip lam q.2.2.2) * (qHermiteConst lam * ((h : ℝ) + 1)) +
                wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 * (L_e * ((h : ℝ) + 1) ^ 3)) * dXY)) =
            (2 * (wallGLip lam q.1 * wallGBd lam q.1 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGLip lam q.2.1 * wallGBd lam q.2.1 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGLip lam q.2.2.1 * wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGLip lam q.2.2.2 * wallGBd lam q.2.2.2) *
                qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 4 +
              4 * (wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2) *
                (L_e * qHermiteConst lam ^ 3) * ((h : ℝ) + 1) ^ 6) * dXY := by ring
        have hnn1 : 0 ≤ 2 * (wallGLip lam q.1 * wallGBd lam q.1 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2 +
              wallGBd lam q.1 ^ 2 * wallGLip lam q.2.1 * wallGBd lam q.2.1 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2 +
              wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGLip lam q.2.2.1 * wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 ^ 2 +
              wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGLip lam q.2.2.2 * wallGBd lam q.2.2.2) *
              qHermiteConst lam ^ 4 := by
          have := hgb_nn q.1; have := hgb_nn q.2.1; have := hgb_nn q.2.2.1; have := hgb_nn q.2.2.2
          have := wallGLip_nonneg hl q.1; have := wallGLip_nonneg hl q.2.1
          have := wallGLip_nonneg hl q.2.2.1; have := wallGLip_nonneg hl q.2.2.2; positivity
        have hnn2 : 0 ≤ 4 * (wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2) *
            (L_e * qHermiteConst lam ^ 3) := by positivity
        have hm1 := mul_le_mul_of_nonneg_left h4_le_7 hnn1
        have hm2 := mul_le_mul_of_nonneg_left h6_le_7 hnn2
        have hstep1_rhs :
            (2 * (wallGLip lam q.1 * wallGBd lam q.1 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGLip lam q.2.1 * wallGBd lam q.2.1 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGLip lam q.2.2.1 * wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGLip lam q.2.2.2 * wallGBd lam q.2.2.2) *
                qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 7 +
              4 * (wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2) *
                (L_e * qHermiteConst lam ^ 3) * ((h : ℝ) + 1) ^ 7) * dXY =
            (2 * (wallGLip lam q.1 * wallGBd lam q.1 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGLip lam q.2.1 * wallGBd lam q.2.1 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGLip lam q.2.2.1 * wallGBd lam q.2.2.1 * wallGBd lam q.2.2.2 ^ 2 +
                  wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGLip lam q.2.2.2 * wallGBd lam q.2.2.2) *
                qHermiteConst lam ^ 4 +
              4 * (wallGBd lam q.1 ^ 2 * wallGBd lam q.2.1 ^ 2 * wallGBd lam q.2.2.1 ^ 2 * wallGBd lam q.2.2.2 ^ 2) *
                (L_e * qHermiteConst lam ^ 3)) * (((h : ℝ) + 1) ^ 7 * dXY) := by ring
        have hstep1 := ((add_le_add (add_le_add (add_le_add ha0 ha1) ha2) ha3).trans_eq hsum4_eq).trans
          ((mul_le_mul_of_nonneg_right (add_le_add hm1 hm2) hdXY_nn).trans_eq hstep1_rhs)
        have hstep2 := hrc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep1 (norm_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _))
        have hwc_nn : 0 ≤ wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2 := by
          have := wallGCoeff_nonneg hl q.1; have := wallGCoeff_nonneg hl q.2.1
          have := wallGCoeff_nonneg hl q.2.2.1; have := wallGCoeff_nonneg hl q.2.2.2; positivity
        exact (mul_le_mul_of_nonneg_left hstep2 hwc_nn).trans_eq (by dsimp only [maj]; ring)
      calc ‖∑' q, _‖ ≤ ∑' q, ‖_‖ := norm_tsum_le_tsum_norm (hmaj_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_q)
        _ ≤ ∑' q, maj q := Summable.tsum_le_tsum hbd_q (hmaj_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_q) hmaj_sum
        _ = _ := hmaj_tsum
    have hdiff_eq : (rawFourCycleObs4 lam X s h M₁ M₂ M₃ M₄ - rawFourCycleObs4 lam Y s h M₁ M₂ M₃ M₄).toSub.val =
        hermCyclicProj h (fun m => rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄ m - rawFourCycleCoord4 lam Y M₁ M₂ M₃ M₄ m) := by
      change hermCyclicProj h (rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄) -
        hermCyclicProj h (rawFourCycleCoord4 lam Y M₁ M₂ M₃ M₄) = _
      rw [← map_sub]; rfl
    change hsNorm s (rawFourCycleObs4 lam X s h M₁ M₂ M₃ M₄ - rawFourCycleObs4 lam Y s h M₁ M₂ M₃ M₄).toSub.val ≤ _
    rw [hdiff_eq]
    have hnorm := hhs_from_coord (fun m => rawFourCycleCoord4 lam X M₁ M₂ M₃ M₄ m - rawFourCycleCoord4 lam Y M₁ M₂ M₃ M₄ m)
      (by positivity) hcoord_diff
    refine hnorm.trans ?_
    have h1 : 4 * (2 * K_lip * K_sup ^ 3 * qHermiteConst lam ^ 4 + K_sup ^ 4 * L_e * qHermiteConst lam ^ 3) ≤ C_lip := by
      dsimp only [C_lip]; linarith
    have hrew : ((h : ℝ) + 1) ^ (4 * s + 4) *
        (4 * (2 * K_lip * K_sup ^ 3 * qHermiteConst lam ^ 4 + K_sup ^ 4 * L_e * qHermiteConst lam ^ 3) *
          ((h : ℝ) + 1) ^ 7 * dXY * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) =
        (4 * (2 * K_lip * K_sup ^ 3 * qHermiteConst lam ^ 4 + K_sup ^ 4 * L_e * qHermiteConst lam ^ 3)) *
          ((h : ℝ) + 1) ^ (4 * s + 11) * dXY * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
      rw [show 4 * s + 11 = (4 * s + 4) + 7 by omega, pow_add]; ring
    rw [hrew]; gcongr

/-- **Exact Quantile-to-Cell Distance Bound (`|γ_p - slotRep p| ≤ quantileWidthConst hl * J^{-2/3}`):**
whenever `0 < D`, `J₀ ∣ D`, and `J ∣ D`, every classical quantile `classicalLocation hl p` lies in
its own fine cell `[coarseEndpoint b, coarseEndpoint (b + 1)]`, hence within `coarseMeshDiam hl hJ`
of the midpoint representative `slotRep hl hJ₀ hJ perm p`. -/
theorem classicalLocation_sub_slotRep_le {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D)) (p : Fin D) :
    |classicalLocation hl p - slotRep hl hJ₀ hJ perm p| ≤
      quantileWidthConst hl * (J : ℝ) ^ (-(2 / 3 : ℝ)) := by
  let b : Fin J := (jointSlot D J₀ J hJ₀ hJ perm p).2
  have hb_val : b.val = p.val / (D / J) := jointSlot_newCoord hD hJ₀ hJ hJ₀D hJD perm p
  have hq_pos : 0 < D / J := Nat.div_pos (Nat.le_of_dvd hD hJD) hJ
  have hD_eq : J * (D / J) = D := Nat.mul_div_cancel' hJD
  have hlo_nat : b.val * (D / J) ≤ p.val := by rw [hb_val]; exact Nat.div_mul_le_self _ _
  have hhi_nat : p.val + 1 ≤ (b.val + 1) * (D / J) := by
    have : p.val < (p.val / (D / J) + 1) * (D / J) := by
      rw [add_mul, one_mul]; linarith [Nat.div_add_mod p.val (D / J), Nat.mod_lt p.val hq_pos]
    rw [hb_val]; omega
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hlo_cum : (b.val : ℝ) / (J : ℝ) ≤ (p.val + 1 : ℝ) / (D : ℝ) := by
    rw [div_le_div_iff₀ hJpos hDpos]
    have h1 : ((b.val * (D / J) : ℕ) : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hlo_nat
    have h2 : (D : ℝ) = (J : ℝ) * ((D / J : ℕ) : ℝ) := by exact_mod_cast hD_eq.symm
    rw [h2]; push_cast at h1; nlinarith
  have hhi_cum : (p.val + 1 : ℝ) / (D : ℝ) ≤ ((b.val + 1 : ℕ) : ℝ) / (J : ℝ) := by
    rw [div_le_div_iff₀ hDpos hJpos]
    have h1 : ((p.val + 1 : ℕ) : ℝ) ≤ (((b.val + 1) * (D / J) : ℕ) : ℝ) := by exact_mod_cast hhi_nat
    have h2 : (D : ℝ) = (J : ℝ) * ((D / J : ℕ) : ℝ) := by exact_mod_cast hD_eq.symm
    rw [h2]; push_cast at h1 ⊢; nlinarith
  have hγ_mem : classicalLocation hl p ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    abs_le.mp (raw_locations hl p).1
  have hγ_cum : cumulative lam (classicalLocation hl p) = (p.val + 1 : ℝ) / (D : ℝ) :=
    (raw_locations hl p).2.1
  have hmono := (cumulative_geometry hl).2.1
  have hlo_pt : coarseEndpoint hl hJ b.val b.isLt.le ≤ classicalLocation hl p := by
    by_contra hlt; push_neg at hlt
    have hlt_c := hmono hγ_mem (coarseEndpoint_mem hl hJ b.val b.isLt.le) hlt
    rw [hγ_cum, coarseEndpoint_cumulative hl hJ b.val b.isLt.le] at hlt_c
    linarith
  have hhi_pt : classicalLocation hl p ≤ coarseEndpoint hl hJ (b.val + 1) b.isLt := by
    by_contra hlt; push_neg at hlt
    have hlt_c := hmono (coarseEndpoint_mem hl hJ (b.val + 1) b.isLt) hγ_mem hlt
    rw [hγ_cum, coarseEndpoint_cumulative hl hJ (b.val + 1) b.isLt] at hlt_c
    linarith
  have hsub : |classicalLocation hl p - slotRep hl hJ₀ hJ perm p| ≤
      coarseEndpoint hl hJ (b.val + 1) b.isLt - coarseEndpoint hl hJ b.val b.isLt.le := by
    change |classicalLocation hl p - newCellRep hl hJ b| ≤ _
    unfold newCellRep; rw [abs_le]; constructor <;> linarith
  have hw : coarseEndpoint hl hJ (b.val + 1) b.isLt - coarseEndpoint hl hJ b.val b.isLt.le ≤
      coarseMeshDiam hl hJ := by
    rw [← width_eq_coarseEndpoint_sub hl hJ b]
    exact width_le_coarseMeshDiam hl hJ b
  exact (hsub.trans hw).trans (coarseMeshDiam_le hl hJ)

end RawFourCycleBounds

/-! ### Section 3: Actual Physical Sample Observable, Conditional Expectation, `physRawMeanMap`, Bochner `C²`, and Fubini Conditioning -/

section PhysicalRawMeanMap

/-- Clamped raw coordinate map `X ↦ (p ↦ clampInterval (wall lam) (X p))`. -/
def clampWall (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) : Fin D → ℝ :=
  fun p => clampInterval (wall lam) (X p)

theorem clampWall_order {lam : ℝ} (hl : 0 < lam) {D : ℕ} (X : Fin D → ℝ) :
    order lam (clampWall lam X) := fun p =>
  abs_le.mpr (clampInterval_mem (wall_pos hl).le (X p))

theorem clampWall_eq_self {lam : ℝ} {D : ℕ} {X : Fin D → ℝ} (hX : order lam X) :
    clampWall lam X = X := funext fun p => clampInterval_of_mem (abs_le.mp (hX p))

theorem continuous_clampWall (lam : ℝ) (D : ℕ) : Continuous (clampWall lam (D := D)) :=
  continuous_pi fun p => (continuous_const.max (continuous_const.min (continuous_apply p)))

/-- Actual raw-coordinate sample four-cycle observable at `(w, ξ)` (evaluating `rawFourCycleObs`
at the actual raw spectrum `w.1` of `FactorySpace`). -/
def sampleRawFourCycle {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) : HsHead s h :=
  (HsHead.toSubEquiv s h).symm
    (rawFourCycleObs lam w.1 h
      (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w))

/-- Exact first Fréchet derivative of `sampleRawFourCycle` at `ξ` (zero off `goodAdmitted ∧ chartEventE`). -/
def sampleRawFourCycleDeriv1 {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) : HsOp s h :=
  if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    let M := unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)
    let M' (η : HsHead s h) := unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
    let F4 := rawFourCycleObs4 lam w.1 s h
    LinearMap.toContinuousLinearMap
      { toFun := fun η => F4 (M' η) M M M + F4 M (M' η) M M + F4 M M (M' η) M + F4 M M M (M' η)
        map_add' := fun η₁ η₂ => by
          have hM' : M' (η₁ + η₂) = M' η₁ + M' η₂ := by dsimp only [M']; rw [chartBlocksDeriv1_add]; ext i j; rfl
          have hadd : ∀ A B C₁ C₂ E₁ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
              (F4 (C₁ + C₂) A B E₁ = F4 C₁ A B E₁ + F4 C₂ A B E₁) ∧
              (F4 A (C₁ + C₂) B E₁ = F4 A C₁ B E₁ + F4 A C₂ B E₁) ∧
              (F4 A B (C₁ + C₂) E₁ = F4 A B C₁ E₁ + F4 A B C₂ E₁) ∧
              (F4 A B E₁ (C₁ + C₂) = F4 A B E₁ C₁ + F4 A B E₁ C₂) := fun A B C₁ C₂ E₁ => by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (
              ext1; ext1; change hermCyclicProj h _ = hermCyclicProj h _ + hermCyclicProj h _
              rw [← map_add]; congr 1; funext m
              simp only [rawFourCycleCoord4, Pi.add_apply, Matrix.add_apply]
              rw [← mul_add]; congr 1; simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring)
          rw [hM', (hadd M M (M' η₁) (M' η₂) M).1, (hadd M M (M' η₁) (M' η₂) M).2.1,
            (hadd M M (M' η₁) (M' η₂) M).2.2.1, (hadd M M (M' η₁) (M' η₂) M).2.2.2]; abel
        map_smul' := fun c η => by
          have hM' : M' (c • η) = (c : ℂ) • M' η := by dsimp only [M']; rw [chartBlocksDeriv1_smul]; ext i j; rfl
          have hsm : ∀ A B C₁ E₁ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
              (F4 ((c : ℂ) • C₁) A B E₁ = c • F4 C₁ A B E₁) ∧
              (F4 A ((c : ℂ) • C₁) B E₁ = c • F4 A C₁ B E₁) ∧
              (F4 A B ((c : ℂ) • C₁) E₁ = c • F4 A B C₁ E₁) ∧
              (F4 A B E₁ ((c : ℂ) • C₁) = c • F4 A B E₁ C₁) := fun A B C₁ E₁ => by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (
              ext1; ext1; change hermCyclicProj h _ = c • hermCyclicProj h _
              rw [← map_smul]; congr 1; funext m
              simp only [rawFourCycleCoord4, Pi.smul_apply, Complex.real_smul, Matrix.smul_apply, smul_eq_mul]
              rw [mul_left_comm]; congr 1
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring)
          simp only [RingHom.id_apply]
          rw [hM', (hsm M M (M' η) M).1, (hsm M M (M' η) M).2.1,
            (hsm M M (M' η) M).2.2.1, (hsm M M (M' η) M).2.2.2]
          simp only [smul_add] }
  else 0

/-- Exact 16-term second Fréchet derivative of `sampleRawFourCycle` at `ξ`. -/
def sampleRawFourCycleDeriv2 {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) :
    HsHead s h →L[ℝ] HsOp s h :=
  if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    let M := unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)
    let M' (η : HsHead s h) := unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
    let M'' (η₁ η₂ : HsHead s h) := unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)
    let F4 := rawFourCycleObs4 lam w.1 s h
    let term (η₁ η₂ : HsHead s h) : HsHead s h :=
      (F4 (M'' η₁ η₂) M M M + F4 M (M'' η₁ η₂) M M + F4 M M (M'' η₁ η₂) M + F4 M M M (M'' η₁ η₂)) +
      (F4 (M' η₁) (M' η₂) M M + F4 (M' η₁) M (M' η₂) M + F4 (M' η₁) M M (M' η₂) +
       F4 (M' η₂) (M' η₁) M M + F4 M (M' η₁) (M' η₂) M + F4 M (M' η₁) M (M' η₂) +
       F4 (M' η₂) M (M' η₁) M + F4 M (M' η₂) (M' η₁) M + F4 M M (M' η₁) (M' η₂) +
       F4 (M' η₂) M M (M' η₁) + F4 M (M' η₂) M (M' η₁) + F4 M M (M' η₂) (M' η₁))
    have hF4_add : ∀ A B C₁ C₂ E₁ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
        (F4 (C₁ + C₂) A B E₁ = F4 C₁ A B E₁ + F4 C₂ A B E₁) ∧
        (F4 A (C₁ + C₂) B E₁ = F4 A C₁ B E₁ + F4 A C₂ B E₁) ∧
        (F4 A B (C₁ + C₂) E₁ = F4 A B C₁ E₁ + F4 A B C₂ E₁) ∧
        (F4 A B E₁ (C₁ + C₂) = F4 A B E₁ C₁ + F4 A B E₁ C₂) := fun A B C₁ C₂ E₁ => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (
        ext1; ext1; change hermCyclicProj h _ = hermCyclicProj h _ + hermCyclicProj h _
        rw [← map_add]; congr 1; funext m
        simp only [rawFourCycleCoord4, Pi.add_apply, Matrix.add_apply]
        rw [← mul_add]; congr 1; simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring)
    have hF4_smul : ∀ (c : ℝ) (A B C₁ E₁ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ),
        (F4 ((c : ℂ) • C₁) A B E₁ = c • F4 C₁ A B E₁) ∧
        (F4 A ((c : ℂ) • C₁) B E₁ = c • F4 A C₁ B E₁) ∧
        (F4 A B ((c : ℂ) • C₁) E₁ = c • F4 A B C₁ E₁) ∧
        (F4 A B E₁ ((c : ℂ) • C₁) = c • F4 A B E₁ C₁) := fun c A B C₁ E₁ => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (
        ext1; ext1; change hermCyclicProj h _ = c • hermCyclicProj h _
        rw [← map_smul]; congr 1; funext m
        simp only [rawFourCycleCoord4, Pi.smul_apply, Complex.real_smul, Matrix.smul_apply, smul_eq_mul]
        rw [mul_left_comm]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring)
    have hF4_a1 := fun A B C₁ C₂ E₁ => (hF4_add A B C₁ C₂ E₁).1
    have hF4_a2 := fun A B C₁ C₂ E₁ => (hF4_add A B C₁ C₂ E₁).2.1
    have hF4_a3 := fun A B C₁ C₂ E₁ => (hF4_add A B C₁ C₂ E₁).2.2.1
    have hF4_a4 := fun A B C₁ C₂ E₁ => (hF4_add A B C₁ C₂ E₁).2.2.2
    have hF4_s1 := fun c A B C₁ E₁ => (hF4_smul c A B C₁ E₁).1
    have hF4_s2 := fun c A B C₁ E₁ => (hF4_smul c A B C₁ E₁).2.1
    have hF4_s3 := fun c A B C₁ E₁ => (hF4_smul c A B C₁ E₁).2.2.1
    have hF4_s4 := fun c A B C₁ E₁ => (hF4_smul c A B C₁ E₁).2.2.2
    LinearMap.toContinuousLinearMap
      { toFun := fun η₁ => LinearMap.toContinuousLinearMap
          { toFun := fun η₂ => term η₁ η₂
            map_add' := fun a b => by
              have h1 : M' (a + b) = M' a + M' b := by dsimp only [M']; rw [chartBlocksDeriv1_add]; ext i j; rfl
              have h2 : M'' η₁ (a + b) = M'' η₁ a + M'' η₁ b := by dsimp only [M'']; rw [chartBlocksDeriv2_add_right]; ext i j; rfl
              dsimp only [term]; rw [h1, h2]; simp only [hF4_a1, hF4_a2, hF4_a3, hF4_a4]; abel
            map_smul' := fun c a => by
              have h1 : M' (c • a) = (c : ℂ) • M' a := by dsimp only [M']; rw [chartBlocksDeriv1_smul]; ext i j; rfl
              have h2 : M'' η₁ (c • a) = (c : ℂ) • M'' η₁ a := by dsimp only [M'']; rw [chartBlocksDeriv2_smul_right]; ext i j; rfl
              simp only [RingHom.id_apply]; dsimp only [term]; rw [h1, h2]
              simp only [hF4_s1, hF4_s2, hF4_s3, hF4_s4, smul_add] }
        map_add' := fun a b => by
          ext η₂
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.add_apply]
          have h1 : M' (a + b) = M' a + M' b := by dsimp only [M']; rw [chartBlocksDeriv1_add]; ext i j; rfl
          have h2 : M'' (a + b) η₂ = M'' a η₂ + M'' b η₂ := by dsimp only [M'']; rw [chartBlocksDeriv2_add_left]; ext i j; rfl
          dsimp only [term]; rw [h1, h2]; simp only [hF4_a1, hF4_a2, hF4_a3, hF4_a4]; abel
        map_smul' := fun c a => by
          ext η₂
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.smul_apply, RingHom.id_apply]
          have h1 : M' (c • a) = (c : ℂ) • M' a := by dsimp only [M']; rw [chartBlocksDeriv1_smul]; ext i j; rfl
          have h2 : M'' (c • a) η₂ = (c : ℂ) • M'' a η₂ := by dsimp only [M'']; rw [chartBlocksDeriv2_smul_left]; ext i j; rfl
          dsimp only [term]; rw [h1, h2]; simp only [hF4_s1, hF4_s2, hF4_s3, hF4_s4, smul_add] }
  else 0

/-- Helper: `HasFDerivAt` for any 4-product of entrywise-differentiable matrix curves fed into `rawFourCycleObs4`. -/
theorem hasFDerivAt_rawFourCycleObs4_comp (lam : ℝ) {D : ℕ} (X : Fin D → ℝ) (s h : ℕ)
    (A₁ A₂ A₃ A₄ : HsHead s h → Matrix (Fin D) (Fin D) ℂ)
    (dA₁ dA₂ dA₃ dA₄ : HsHead s h →ₗ[ℝ] Matrix (Fin D) (Fin D) ℂ)
    (ξ : HsHead s h)
    (h1 : ∀ a b, HasFDerivAt (fun x => A₁ x a b)
      (LinearMap.toContinuousLinearMap { toFun := fun η => dA₁ η a b, map_add' := fun x y => by simp, map_smul' := fun c x => by rw [map_smul]; rfl }) ξ)
    (h2 : ∀ a b, HasFDerivAt (fun x => A₂ x a b)
      (LinearMap.toContinuousLinearMap { toFun := fun η => dA₂ η a b, map_add' := fun x y => by simp, map_smul' := fun c x => by rw [map_smul]; rfl }) ξ)
    (h3 : ∀ a b, HasFDerivAt (fun x => A₃ x a b)
      (LinearMap.toContinuousLinearMap { toFun := fun η => dA₃ η a b, map_add' := fun x y => by simp, map_smul' := fun c x => by rw [map_smul]; rfl }) ξ)
    (h4 : ∀ a b, HasFDerivAt (fun x => A₄ x a b)
      (LinearMap.toContinuousLinearMap { toFun := fun η => dA₄ η a b, map_add' := fun x y => by simp, map_smul' := fun c x => by rw [map_smul]; rfl }) ξ) :
    let F4 := rawFourCycleObs4 lam X s h
    HasFDerivAt (fun x => F4 (A₁ x) (A₂ x) (A₃ x) (A₄ x))
      (LinearMap.toContinuousLinearMap
        { toFun := fun η =>
            F4 (dA₁ η) (A₂ ξ) (A₃ ξ) (A₄ ξ) + F4 (A₁ ξ) (dA₂ η) (A₃ ξ) (A₄ ξ) +
            F4 (A₁ ξ) (A₂ ξ) (dA₃ η) (A₄ ξ) + F4 (A₁ ξ) (A₂ ξ) (A₃ ξ) (dA₄ η)
          map_add' := fun η₁ η₂ => by
            ext1; ext1
            simp only [F4, rawFourCycleObs4, HsHead.add_toSub, Submodule.coe_add,
              HsHead.toSubEquiv, LinearEquiv.coe_symm_mk, ← map_add]
            congr 1; funext m
            simp only [rawFourCycleCoord4, Pi.add_apply, map_add, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
          map_smul' := fun (c : ℝ) η => by
            ext1; ext1
            simp only [F4, rawFourCycleObs4, RingHom.id_apply, HsHead.smul_toSub, HsHead.add_toSub,
              Submodule.coe_smul, Submodule.coe_add, HsHead.toSubEquiv, LinearEquiv.coe_symm_mk, ← map_add]
            rw [← map_smul (hermCyclicProj h)]; congr 1; funext m
            simp only [rawFourCycleCoord4, Pi.add_apply, Pi.smul_apply, map_smul,
              Matrix.smul_apply, Complex.real_smul, ← mul_add, ← Finset.sum_add_distrib]
            rw [mul_left_comm]; congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring })
      ξ := by
  let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
        map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
        map_smul' := fun c u => by ext1; ext1; exact map_smul (hermCyclicProj h) c u }
  let Lcoord (m : HeadIdx4 h) : HsHead s h →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η =>
          rawFourCycleCoord4 lam X (dA₁ η) (A₂ ξ) (A₃ ξ) (A₄ ξ) m +
          rawFourCycleCoord4 lam X (A₁ ξ) (dA₂ η) (A₃ ξ) (A₄ ξ) m +
          rawFourCycleCoord4 lam X (A₁ ξ) (A₂ ξ) (dA₃ η) (A₄ ξ) m +
          rawFourCycleCoord4 lam X (A₁ ξ) (A₂ ξ) (A₃ ξ) (dA₄ η) m
        map_add' := fun η₁ η₂ => by
          simp only [rawFourCycleCoord4, map_add, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
        map_smul' := fun (c : ℝ) η => by
          simp only [rawFourCycleCoord4, RingHom.id_apply, map_smul, Matrix.smul_apply,
            Complex.real_smul, ← mul_add, ← Finset.sum_add_distrib, smul_eq_mul]
          rw [mul_left_comm]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring }
  have hpi : HasFDerivAt (fun x m => rawFourCycleCoord4 lam X (A₁ x) (A₂ x) (A₃ x) (A₄ x) m)
      (ContinuousLinearMap.pi Lcoord) ξ := by
    refine hasFDerivAt_pi.mpr fun m => ?_
    have hterm : ∀ a b c e : Fin D, HasFDerivAt
        (fun x => rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e *
          A₁ x b a * A₂ x c b * A₃ x e c * A₄ x a e)
        (((rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e * A₂ ξ c b * A₃ ξ e c * A₄ ξ a e) •
            LinearMap.toContinuousLinearMap { toFun := fun η => dA₁ η b a, map_add' := fun x y => by simp, map_smul' := fun c x => by rw [map_smul]; rfl }) +
         ((rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e * A₁ ξ b a * A₃ ξ e c * A₄ ξ a e) •
            LinearMap.toContinuousLinearMap { toFun := fun η => dA₂ η c b, map_add' := fun x y => by simp, map_smul' := fun c x => by rw [map_smul]; rfl }) +
         ((rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e * A₁ ξ b a * A₂ ξ c b * A₄ ξ a e) •
            LinearMap.toContinuousLinearMap { toFun := fun η => dA₃ η e c, map_add' := fun x y => by simp, map_smul' := fun c x => by rw [map_smul]; rfl }) +
         ((rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e * A₁ ξ b a * A₂ ξ c b * A₃ ξ e c) •
            LinearMap.toContinuousLinearMap { toFun := fun η => dA₄ η a e, map_add' := fun x y => by simp, map_smul' := fun c x => by rw [map_smul]; rfl })) ξ := by
      intro a b c e
      have h12 := ((h1 b a).const_mul (rawProfileTensor lam X (Pi.single m (1 : ℂ)) a b c e)).mul (h2 c b)
      have h123 := h12.mul (h3 e c)
      have h1234 := h123.mul (h4 a e)
      refine h1234.congr_fderiv ?_
      ext η; simp [smul_eq_mul]; ring
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun e _ => hterm a b c e
    have hmul := hsum.const_mul ((D : ℝ)⁻¹ : ℂ)
    refine hmul.congr_fderiv ?_
    ext η
    simp only [Lcoord, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul, rawFourCycleCoord4, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
  have hcomp := projCLM.hasFDerivAt.comp ξ hpi
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro η; ext1; ext1
  simp only [projCLM, Lcoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    rawFourCycleObs4, HsHead.add_toSub, Submodule.coe_add, HsHead.toSubEquiv, LinearEquiv.coe_symm_mk,
    ← map_add]
  rfl

/-- Exact 1st Fréchet derivative of `sampleRawFourCycle` at EVERY `ξ : HsHead s h` and EVERY `w`. -/
theorem hasFDerivAt_sampleRawFourCycle {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) :
    HasFDerivAt (sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w)
      (sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) ξ := by
  unfold sampleRawFourCycle sampleRawFourCycleDeriv1
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · rw [if_pos hcond]
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    obtain ⟨hQcore, _⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    have hfun : (fun x : HsHead s h => (HsHead.toSubEquiv s h).symm
          (rawFourCycleObs lam w.1 h
            (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))) =
        fun x => rawFourCycleObs4 lam w.1 s h
          (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
          (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
          (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
          (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) := by
      funext x; rw [rawFourCycleObs4_diag]
      congr 2; unfold permChartMatrix; dsimp only; rw [if_pos hcond]; rfl
    rw [hfun]
    let dM : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
      { toFun := fun η => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
        map_add' := fun a b => by rw [chartBlocksDeriv1_add]; ext i j; rfl
        map_smul' := fun c a => by rw [chartBlocksDeriv1_smul]; ext i j; simp [unblocks, Complex.real_smul] }
    have hdM : ∀ a b : Fin (2 ^ d),
        HasFDerivAt (fun x => unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x) a b)
          (LinearMap.toContinuousLinearMap
            { toFun := fun η => dM η a b
              map_add' := fun x y => by simp
              map_smul' := fun c x => by rw [map_smul]; rfl }) ξ := fun a b => by
      simpa [unblocks, Matrix.submatrix_apply, dM] using
        hasFDerivAt_chartBlocksMat_entry (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore Z
          ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ
    exact hasFDerivAt_rawFourCycleObs4_comp lam w.1 s h _ _ _ _ dM dM dM dM ξ hdM hdM hdM hdM
  · rw [if_neg hcond]
    have hconst : (fun x : HsHead s h => (HsHead.toSubEquiv s h).symm
          (rawFourCycleObs lam w.1 h
            (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))) =
        fun _ => (HsHead.toSubEquiv s h).symm
          (rawFourCycleObs lam w.1 h (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀)) := by
      funext x; congr 2; unfold permChartMatrix factoryBaseMat; dsimp only; rw [if_neg hcond]
    rw [hconst]; exact hasFDerivAt_const _ ξ

/-- Exact 2nd Fréchet derivative of `sampleRawFourCycle` at EVERY `ξ : HsHead s h` and EVERY `w`. -/
theorem hasFDerivAt_sampleRawFourCycleDeriv1 {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) :
    HasFDerivAt (sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w)
      (sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) ξ := by
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    obtain ⟨hQcore, _⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let dM : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
      { toFun := fun η => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
        map_add' := fun a b => by rw [chartBlocksDeriv1_add]; ext i j; rfl
        map_smul' := fun c a => by rw [chartBlocksDeriv1_smul]; ext i j; simp [unblocks, Complex.real_smul] }
    have hdM : ∀ a b : Fin (2 ^ d),
        HasFDerivAt (fun x => unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x) a b)
          (LinearMap.toContinuousLinearMap
            { toFun := fun η => dM η a b
              map_add' := fun x y => by simp
              map_smul' := fun c x => by rw [map_smul]; rfl }) ξ := fun a b => by
      simpa [unblocks, Matrix.submatrix_apply, dM] using
        hasFDerivAt_chartBlocksMat_entry (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore Z
          ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ
    have hpt : ∀ η₁ : HsHead s h,
        HasFDerivAt
          (fun x => sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x η₁)
          ((sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ).flip η₁) ξ := fun η₁ => by
      let dM1 : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
        { toFun := fun η₂ => unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)
          map_add' := fun a b => by rw [chartBlocksDeriv2_add_right]; ext i j; rfl
          map_smul' := fun c a => by rw [chartBlocksDeriv2_smul_right]; ext i j; simp [unblocks, Complex.real_smul] }
      have hdM1 : ∀ a b : Fin (2 ^ d),
          HasFDerivAt (fun x => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁) a b)
            (LinearMap.toContinuousLinearMap
              { toFun := fun η₂ => dM1 η₂ a b
                map_add' := fun x y => by simp
                map_smul' := fun c x => by rw [map_smul]; rfl }) ξ := fun a b => by
        simpa [unblocks, Matrix.submatrix_apply, dM1] using
          hasFDerivAt_chartBlocksDeriv1_entry (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore Z η₁
            ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ
      have ht1 := hasFDerivAt_rawFourCycleObs4_comp lam w.1 s h _ _ _ _ dM1 dM dM dM ξ hdM1 hdM hdM hdM
      have ht2 := hasFDerivAt_rawFourCycleObs4_comp lam w.1 s h _ _ _ _ dM dM1 dM dM ξ hdM hdM1 hdM hdM
      have ht3 := hasFDerivAt_rawFourCycleObs4_comp lam w.1 s h _ _ _ _ dM dM dM1 dM ξ hdM hdM hdM1 hdM
      have ht4 := hasFDerivAt_rawFourCycleObs4_comp lam w.1 s h _ _ _ _ dM dM dM dM1 ξ hdM hdM hdM hdM1
      have htot := ((ht1.add ht2).add ht3).add ht4
      have hfn : (fun x => sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x η₁) =
          fun x =>
            rawFourCycleObs4 lam w.1 s h
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            rawFourCycleObs4 lam w.1 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            rawFourCycleObs4 lam w.1 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            rawFourCycleObs4 lam w.1 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁)) := by
        funext x; unfold sampleRawFourCycleDeriv1; rw [if_pos hcond]; rfl
      rw [hfn]
      refine htot.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro η₂
      have hgsym : ∀ u v,
          chartInvSqrtDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v ξ η₂ η₁ =
          chartInvSqrtDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v ξ η₁ η₂ := fun u v => by
        simp only [chartInvSqrtDeriv2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [chartCBilin_symm (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v η₂ η₁]; ring
      have hsym : unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₂ η₁) =
          unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂) := by
        ext i j
        simp only [unblocks, Matrix.submatrix_apply, chartBlocksDeriv2, Matrix.add_apply,
          schurMul, Matrix.of_apply, chartAlphaDeriv2, chartBetaDeriv2, chartBetaDeriv1]
        split_ifs with h1
        · rw [hgsym]; ring
        · ring
      dsimp only [ContinuousLinearMap.flip_apply, sampleRawFourCycleDeriv2]
      rw [if_pos hcond]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.add_apply, dM, dM1]
      dsimp only [sl, Q_base, Q_mat, Z] at hsym ⊢
      rw [hsym]; abel
    let b := Module.finBasis ℝ (HsHead s h)
    let evalCLM : (Fin (Module.finrank ℝ (HsHead s h)) → HsHead s h) →L[ℝ] HsOp s h :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => LinearMap.toContinuousLinearMap
            { toFun := fun x => ∑ i, (b.repr x i) • v i
              map_add' := fun x y => by simp [map_add, add_smul, Finset.sum_add_distrib]
              map_smul' := fun c x => by simp [map_smul, SemigroupAction.mul_smul, Finset.smul_sum] }
          map_add' := fun u v => by ext x; simp [smul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by ext x; simp [smul_comm _ c, Finset.smul_sum] }
    have heval_eq : ∀ T : HsOp s h, evalCLM (fun i => T (b i)) = T := fun T => by
      apply ContinuousLinearMap.ext; intro x
      simp only [evalCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [← b.sum_repr x]
      rw [_root_.map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have hpi : HasFDerivAt
        (fun x i => sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x (b i))
        (ContinuousLinearMap.pi fun i =>
          (sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ).flip (b i)) ξ :=
      hasFDerivAt_pi.mpr fun i => hpt (b i)
    have hcomp := evalCLM.hasFDerivAt.comp ξ hpi
    have hfeq : sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w =
        evalCLM ∘ fun x i => sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x (b i) := by
      funext x; exact (heval_eq _).symm
    have hLeq : sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ =
        evalCLM.comp (ContinuousLinearMap.pi fun i =>
          (sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ).flip (b i)) := by
      apply ContinuousLinearMap.ext; intro η₂; apply ContinuousLinearMap.ext; intro η₁
      have h1 := congrArg (fun T : HsOp s h => T η₁)
        (heval_eq (sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ η₂))
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.flip_apply] using h1.symm
    rw [hfeq, hLeq]; exact hcomp
  · unfold sampleRawFourCycleDeriv1 sampleRawFourCycleDeriv2
    simp_rw [if_neg hcond]
    exact hasFDerivAt_const (0 : HsOp s h) ξ

/-- Exact coincidence of `sampleRawFourCycle`, `Deriv1`, and `Deriv2` at `X = slotRep hl hJ₀ hJ w.2.2`
with the cell-evaluated `sampleFourCycle`, `Deriv1`, and `Deriv2`. -/
theorem sampleRawFourCycle_eq_sampleFourCycle_slotRep {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ)
    (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) :
    let w_cell : FactorySpace (2 ^ d) J₀ := (slotRep hl hJ₀ hJ w.2.2, w.2)
    sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w_cell ξ =
      sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ ∧
    sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w_cell ξ =
      sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ ∧
    sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w_cell ξ =
      sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ := by
  intro w_cell
  have hpm : permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w_cell =
      permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w := rfl
  have hobs4 : ∀ M₁ M₂ M₃ M₄ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
      rawFourCycleObs4 lam w_cell.1 s h M₁ M₂ M₃ M₄ =
      cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M₁ M₂ M₃ M₄ := fun M₁ M₂ M₃ M₄ =>
    rawFourCycleObs4_slotRep hl hJ₀ hJ w.2.2 s h M₁ M₂ M₃ M₄
  refine ⟨?_, ?_, ?_⟩
  · unfold sampleRawFourCycle sampleFourCycle
    rw [hpm]
    have h1 := rawFourCycleObs4_diag lam w_cell.1 s h
      (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w)
    have h2 := cellFourCycleObs4_diag hl hJ₀ hJ w.2.2 s h
      (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w)
    rw [← h1, ← h2, hobs4]
  · unfold sampleRawFourCycleDeriv1 sampleFourCycleDeriv1
    dsimp only [w_cell]
    split_ifs with hcond
    · ext η
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      simp only [rawFourCycleObs4_slotRep]
    · rfl
  · unfold sampleRawFourCycleDeriv2 sampleFourCycleDeriv2
    dsimp only [w_cell]
    split_ifs with hcond
    · ext η₁ η₂
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      simp only [rawFourCycleObs4_slotRep]
    · rfl

/-- **Combined Zero-`D`-Loss Ceilings & Universal `ℓ²` Raw-Coordinate Lipschitz Bounds (`k = 0, 1, 2`):**
on `‖ξ‖ ≤ chartFixedRadius A_star G_star`:
1. For EVERY `w` with `order lam w.1`, all three (`sampleRawFourCycle`, `Deriv1`, `Deriv2`) are
   bounded by `C_B * (h + 1)^{4s + 8}` (uniform across `d, J₀, J, Q₀, w, ξ`).
2. For ANY two wall-ordered configurations `X, Y` (`order lam X ∧ order lam Y`) and ANY inner fiber
   `uv`, all three differences between `(X, uv)` and `(Y, uv)` are bounded by
   `C_L * (h + 1)^{4s + 11} * √(D⁻¹ ∑ |X p - Y p|²)`. -/
theorem sampleRawFourCycle_wall_bounds {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s)
    {Mbar A_star G_star : ℝ} (hMbar : 0 ≤ Mbar) (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) :
    ∃ C_B C_L : ℝ, 0 < C_B ∧ 0 < C_L ∧
      (∀ {d : ℕ} (_hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
        (εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
        (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
        (h : ℕ) (w : FactorySpace (2 ^ d) J₀), order lam w.1 →
        ∀ {ξ : HsHead s h}, ‖ξ‖ ≤ chartFixedRadius A_star G_star →
          ‖sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤
            C_B * ((h : ℝ) + 1) ^ (4 * s + 8) ∧
          ‖sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤
            C_B * ((h : ℝ) + 1) ^ (4 * s + 8) ∧
          ‖sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤
            C_B * ((h : ℝ) + 1) ^ (4 * s + 8)) ∧
      (∀ {d : ℕ} (_hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
        (εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
        (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
        (h : ℕ) (X Y : Fin (2 ^ d) → ℝ)
        (uv : (Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) × Equiv.Perm (Fin (2 ^ d))),
        order lam X → order lam Y →
        ∀ {ξ : HsHead s h}, ‖ξ‖ ≤ chartFixedRadius A_star G_star →
          let dXY := Real.sqrt (((2 ^ d : ℕ) : ℝ)⁻¹ * ∑ p : Fin (2 ^ d), |X p - Y p| ^ 2)
          ‖sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ -
            sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ‖ ≤
            C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY ∧
          ‖sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ -
            sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ‖ ≤
            C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY ∧
          ‖sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ -
            sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ‖ ≤
            C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY) := by
  obtain ⟨C_raw, C_lip, hCraw_pos, hClip_pos, hraw_bd, hlip_bd⟩ := rawFourCycleObs4_wall_bounds hl s
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  let M₀ : ℝ := max (Mbar + 1) 3
  have hM₀_nn : 0 ≤ M₀ := le_trans (by norm_num) (le_max_right _ _)
  let r : ℝ := chartFixedRadius A_star G_star
  have hr_pos : 0 < r := chartFixedRadius_pos A_star G_star
  let Z_star : ℝ := C_Z * M₀ ^ 3
  have hZ_nn : 0 ≤ Z_star := by positivity
  let K_C : ℝ := G_star + A_star ^ 2
  obtain ⟨B₀, hB0_def⟩ : ∃ x : ℝ, x = (3 / 2 : ℝ) * ((1 + A_star * r) * M₀ + 2 * (Z_star * r)) := ⟨_, rfl⟩
  obtain ⟨B₁, hB1_def⟩ : ∃ x : ℝ, x = (27 / 8 : ℝ) * K_C * r * ((1 + A_star * r) * M₀ + Z_star * r) +
    (3 / 2 : ℝ) * (A_star * M₀ + 2 * Z_star) := ⟨_, rfl⟩
  obtain ⟨B₂, hB2_def⟩ : ∃ x : ℝ, x = (729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 * ((1 + A_star * r) * M₀ + Z_star * r) +
    (27 / 8 : ℝ) * K_C * ((1 + A_star * r) * M₀ + Z_star * r) +
    (27 / 4 : ℝ) * K_C * r * (A_star * M₀ + Z_star) := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B₀ := by rw [hB0_def]; positivity
  have hB₁ : 0 ≤ B₁ := by rw [hB1_def]; dsimp only [K_C]; positivity
  have hB₂ : 0 ≤ B₂ := by rw [hB2_def]; dsimp only [K_C]; positivity
  obtain ⟨P_mat, hP_def⟩ : ∃ x : ℝ, x = max B₀ M₀ ^ 4 + 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 := ⟨_, rfl⟩
  have hP_nn : 0 ≤ P_mat := by rw [hP_def]; positivity
  obtain ⟨C_B, hCB_def⟩ : ∃ x : ℝ, x = C_raw * P_mat + 1 := ⟨_, rfl⟩
  obtain ⟨C_L, hCL_def⟩ : ∃ x : ℝ, x = C_lip * P_mat + 1 := ⟨_, rfl⟩
  have hCB_pos : 0 < C_B := by rw [hCB_def]; positivity
  have hCL_pos : 0 < C_L := by rw [hCL_def]; positivity
  have hP0 : max B₀ M₀ ^ 4 ≤ P_mat := by
    have h1 : 0 ≤ 4 * B₁ * B₀ ^ 3 := by positivity
    have h2 : 0 ≤ 4 * B₂ * B₀ ^ 3 := by positivity
    have h3 : 0 ≤ 12 * B₁ ^ 2 * B₀ ^ 2 := by positivity
    rw [hP_def]; linarith only [h1, h2, h3]
  have hP1 : 4 * B₁ * B₀ ^ 3 ≤ P_mat := by
    have h0 : 0 ≤ max B₀ M₀ ^ 4 := by positivity
    have h2 : 0 ≤ 4 * B₂ * B₀ ^ 3 := by positivity
    have h3 : 0 ≤ 12 * B₁ ^ 2 * B₀ ^ 2 := by positivity
    rw [hP_def]; linarith only [h0, h2, h3]
  have hP2 : 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 ≤ P_mat := by
    have h0 : 0 ≤ max B₀ M₀ ^ 4 := by positivity
    have h1 : 0 ≤ 4 * B₁ * B₀ ^ 3 := by positivity
    rw [hP_def]; linarith only [h0, h1]
  have hCB0 : C_raw * max B₀ M₀ ^ 4 ≤ C_B := (mul_le_mul_of_nonneg_left hP0 hCraw_pos.le).trans (by rw [hCB_def]; linarith only)
  have hCB1 : C_raw * (4 * B₁ * B₀ ^ 3) ≤ C_B := (mul_le_mul_of_nonneg_left hP1 hCraw_pos.le).trans (by rw [hCB_def]; linarith only)
  have hCB2 : C_raw * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) ≤ C_B := (mul_le_mul_of_nonneg_left hP2 hCraw_pos.le).trans (by rw [hCB_def]; linarith only)
  have hCL0 : C_lip * max B₀ M₀ ^ 4 ≤ C_L := (mul_le_mul_of_nonneg_left hP0 hClip_pos.le).trans (by rw [hCL_def]; linarith only)
  have hCL1 : C_lip * (4 * B₁ * B₀ ^ 3) ≤ C_L := (mul_le_mul_of_nonneg_left hP1 hClip_pos.le).trans (by rw [hCL_def]; linarith only)
  have hCL2 : C_lip * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) ≤ C_L := (mul_le_mul_of_nonneg_left hP2 hClip_pos.le).trans (by rw [hCL_def]; linarith only)
  -- Shared block operator-norm helper:
  have hblocks : ∀ {d : ℕ} (_hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
      (εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
      (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
      (h : ℕ) (U : Fin J₀ → Matrix.unitaryGroup (Fin (2 ^ d / J₀)) ℂ) (perm : Equiv.Perm (Fin (2 ^ d)))
      {ξ : HsHead s h}, ‖ξ‖ ≤ r →
      (‖factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar perm U Q₀‖ ≤ M₀) ∧
      ((goodAdmitted hJ₀ hJ Mbar εH εOcc nBar perm U Q₀ ∧
        chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star perm U) →
        let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
        let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U Q₀
        let Z := chartZLin hl hJ₀ hJ perm (unblocks sl Q_base) s h
        ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ≤ B₀ ∧
        (∀ η, ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)‖ ≤ B₁ * ‖η‖) ∧
        (∀ η₁ η₂, ‖unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)‖ ≤
          B₂ * ‖η₁‖ * ‖η₂‖)) := by
    intro d hd J₀ J hJ₀ hJ εH εOcc nBar Q₀ h U perm ξ hξ
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ perm
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar perm U Q₀
    let Q_mat := unblocks sl Q_base
    obtain ⟨hQcore, hQnorm⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar perm U Q₀
    have hQmat_herm : Q_mat.IsHermitian := isHermitian_unblocks sl hQcore.self_adjoint
    have hQmat_norm : ‖Q_mat‖ ≤ M₀ := by rw [l2_opNorm_unblocks]; exact hQnorm
    refine ⟨hQmat_norm, fun hcond => ?_⟩
    let Z := chartZLin hl hJ₀ hJ perm Q_mat s h
    have hZ_norm : ∀ x : HsHead s h, ‖Z x‖ ≤ Z_star * ‖x‖ := fun x => by
      dsimp only [Z, chartZLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [l2_opNorm_asBlocks]
      have h1 := (hCZ hJ₀ hJ perm x.toSub.property).1 hQmat_herm
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQmat_norm 3) hCZ_pos.le)
        (Real.sqrt_nonneg _))
    have hA_norm : ∀ x : HsHead s h,
        ‖schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x)‖ ≤
          A_star * ‖x‖ := fun x => by
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v 0) = 0 := by
          ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
        rw [h0, ContinuousLinearMap.opNorm_zero, norm_zero, mul_zero]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let x₁ : HsHead s h := ‖x‖⁻¹ • x
        have hx₁ : hsNorm s x₁.toSub.val ≤ 1 := by
          change ‖x₁‖ ≤ 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
        have hE1 := (hcond.2 x₁.toSub.val x₁.toSub.property hx₁).1
        have hsc : schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x) =
            ‖x‖ • schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x₁) := by
          ext1 A; ext p q
          simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply,
            schurMul, Matrix.of_apply, Complex.real_smul, x₁, map_smul]
          push_cast; field_simp [hxp.ne']
        rw [hsc]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg hxp.le]
        exact (mul_le_mul_of_nonneg_left hE1 hxp.le).trans_eq (mul_comm _ _)
    have hG_norm : ∀ x : HsHead s h,
        ‖schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x x : ℂ))‖ ≤
          G_star * ‖x‖ ^ 2 := fun x => by
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v 0 0 : ℂ)) = 0 := by
          ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
        rw [h0, ContinuousLinearMap.opNorm_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let x₁ : HsHead s h := ‖x‖⁻¹ • x
        have hx₁ : hsNorm s x₁.toSub.val ≤ 1 := by
          change ‖x₁‖ ≤ 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
        have hE2 := (hcond.2 x₁.toSub.val x₁.toSub.property hx₁).2
        have hsc : schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x x : ℂ)) =
            (‖x‖ ^ 2) • schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x₁ x₁ : ℂ)) := by
          ext1 A; ext p q
          simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply,
            schurMul, Matrix.of_apply, Complex.real_smul, x₁, map_smul, LinearMap.smul_apply, smul_eq_mul]
          push_cast; field_simp [hxp.ne']
        rw [hsc]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left hE2 (sq_nonneg _)).trans_eq (mul_comm _ _)
    obtain ⟨hM0, hM1, hM2⟩ := chartBlocks_c2_opNorm_bounds (FibreOf sl) ((2 ^ d : ℕ) : ℝ)
      hM₀_nn hA hG hZ_nn hQcore hQnorm Z hZ_norm hA_norm hG_norm hξ
    exact ⟨by rw [l2_opNorm_unblocks, hB0_def]; exact hM0,
      fun η => by rw [l2_opNorm_unblocks, hB1_def]; exact hM1 η,
      fun η₁ η₂ => by rw [l2_opNorm_unblocks, hB2_def]; exact hM2 η₁ η₂⟩
  -- Abstract 4-linear bound helper: given any `Φ : Matrix → Matrix → Matrix → Matrix → HsHead s h`
  -- bounded by `K * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖`, bounds the 0th, 1st (4-term), and 2nd (16-term) combinations by `K * P_mat`!
  have habs_comb : ∀ {d h : ℕ} (K : ℝ) (hK : 0 ≤ K)
      (Φ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ →
           Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → HsHead s h)
      (hΦ : ∀ A B C E, ‖Φ A B C E‖ ≤ K * ‖A‖ * ‖B‖ * ‖C‖ * ‖E‖)
      (M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
      (M' : HsHead s h → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
      (M'' : HsHead s h → HsHead s h → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
      (hM0 : ‖M‖ ≤ B₀) (hM1 : ∀ η, ‖M' η‖ ≤ B₁ * ‖η‖)
      (hM2 : ∀ η₁ η₂, ‖M'' η₁ η₂‖ ≤ B₂ * ‖η₁‖ * ‖η₂‖),
      ‖Φ M M M M‖ ≤ K * max B₀ M₀ ^ 4 ∧
      (∀ η, ‖Φ (M' η) M M M + Φ M (M' η) M M + Φ M M (M' η) M + Φ M M M (M' η)‖ ≤ K * (4 * B₁ * B₀ ^ 3) * ‖η‖) ∧
      (∀ η₁ η₂, ‖(Φ (M'' η₁ η₂) M M M + Φ M (M'' η₁ η₂) M M + Φ M M (M'' η₁ η₂) M + Φ M M M (M'' η₁ η₂)) +
          (Φ (M' η₁) (M' η₂) M M + Φ (M' η₁) M (M' η₂) M + Φ (M' η₁) M M (M' η₂) +
           Φ (M' η₂) (M' η₁) M M + Φ M (M' η₁) (M' η₂) M + Φ M (M' η₁) M (M' η₂) +
           Φ (M' η₂) M (M' η₁) M + Φ M (M' η₂) (M' η₁) M + Φ M M (M' η₁) (M' η₂) +
           Φ (M' η₂) M M (M' η₁) + Φ M (M' η₂) M (M' η₁) + Φ M M (M' η₂) (M' η₁))‖ ≤
        K * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) * ‖η₁‖ * ‖η₂‖) := by
    intro d h K hK Φ hΦ M M' M'' hM0 hM1 hM2
    refine ⟨?_, fun η => ?_, fun η₁ η₂ => ?_⟩
    · refine (hΦ M M M M).trans ?_
      have h4 : ‖M‖ ^ 4 ≤ max B₀ M₀ ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) hM0 4).trans (pow_le_pow_left₀ hB₀ (le_max_left _ _) 4)
      calc K * ‖M‖ * ‖M‖ * ‖M‖ * ‖M‖ = K * ‖M‖ ^ 4 := by ring
        _ ≤ K * max B₀ M₀ ^ 4 := mul_le_mul_of_nonneg_left h4 hK
    · have hterm : ∀ A B C E, (‖A‖ * ‖B‖ * ‖C‖ * ‖E‖ ≤ B₁ * B₀ ^ 3 * ‖η‖) →
          ‖Φ A B C E‖ ≤ K * (B₁ * B₀ ^ 3) * ‖η‖ := fun A B C E hle =>
        (hΦ A B C E).trans (by
          calc K * ‖A‖ * ‖B‖ * ‖C‖ * ‖E‖ = K * (‖A‖ * ‖B‖ * ‖C‖ * ‖E‖) := by ring
            _ ≤ K * (B₁ * B₀ ^ 3 * ‖η‖) := mul_le_mul_of_nonneg_left hle hK
            _ = K * (B₁ * B₀ ^ 3) * ‖η‖ := by ring)
      have hb : B₁ * ‖η‖ * B₀ * B₀ * B₀ = B₁ * B₀ ^ 3 * ‖η‖ := by ring
      have h1 : ‖Φ (M' η) M M M‖ ≤ K * (B₁ * B₀ ^ 3) * ‖η‖ := hterm _ _ _ _ (by
        have := mul_le_mul (mul_le_mul (mul_le_mul (hM1 η) hM0 (norm_nonneg _) (by positivity)) hM0 (norm_nonneg _) (by positivity)) hM0 (norm_nonneg _) (by positivity); linarith)
      have h2 : ‖Φ M (M' η) M M‖ ≤ K * (B₁ * B₀ ^ 3) * ‖η‖ := hterm _ _ _ _ (by
        have := mul_le_mul (mul_le_mul (mul_le_mul hM0 (hM1 η) (norm_nonneg _) hB₀) hM0 (norm_nonneg _) (by positivity)) hM0 (norm_nonneg _) (by positivity); linarith)
      have h3 : ‖Φ M M (M' η) M‖ ≤ K * (B₁ * B₀ ^ 3) * ‖η‖ := hterm _ _ _ _ (by
        have := mul_le_mul (mul_le_mul (mul_le_mul hM0 hM0 (norm_nonneg _) hB₀) (hM1 η) (norm_nonneg _) (by positivity)) hM0 (norm_nonneg _) (by positivity); linarith)
      have h4 : ‖Φ M M M (M' η)‖ ≤ K * (B₁ * B₀ ^ 3) * ‖η‖ := hterm _ _ _ _ (by
        have := mul_le_mul (mul_le_mul (mul_le_mul hM0 hM0 (norm_nonneg _) hB₀) hM0 (norm_nonneg _) (by positivity)) (hM1 η) (norm_nonneg _) (by positivity); linarith)
      linarith [norm_add_le (Φ (M' η) M M M + Φ M (M' η) M M + Φ M M (M' η) M) (Φ M M M (M' η)),
        norm_add_le (Φ (M' η) M M M + Φ M (M' η) M M) (Φ M M (M' η) M),
        norm_add_le (Φ (M' η) M M M) (Φ M (M' η) M M)]
    · have h2t : ∀ A B C E, (‖A‖ * ‖B‖ * ‖C‖ * ‖E‖ ≤ B₂ * B₀ ^ 3 * ‖η₁‖ * ‖η₂‖) →
          ‖Φ A B C E‖ ≤ K * (B₂ * B₀ ^ 3) * ‖η₁‖ * ‖η₂‖ := fun A B C E hle =>
        (hΦ A B C E).trans (by
          calc K * ‖A‖ * ‖B‖ * ‖C‖ * ‖E‖ = K * (‖A‖ * ‖B‖ * ‖C‖ * ‖E‖) := by ring
            _ ≤ K * (B₂ * B₀ ^ 3 * ‖η₁‖ * ‖η₂‖) := mul_le_mul_of_nonneg_left hle hK
            _ = K * (B₂ * B₀ ^ 3) * ‖η₁‖ * ‖η₂‖ := by ring)
      have h11t : ∀ A B C E, (‖A‖ * ‖B‖ * ‖C‖ * ‖E‖ ≤ B₁ ^ 2 * B₀ ^ 2 * ‖η₁‖ * ‖η₂‖) →
          ‖Φ A B C E‖ ≤ K * (B₁ ^ 2 * B₀ ^ 2) * ‖η₁‖ * ‖η₂‖ := fun A B C E hle =>
        (hΦ A B C E).trans (by
          calc K * ‖A‖ * ‖B‖ * ‖C‖ * ‖E‖ = K * (‖A‖ * ‖B‖ * ‖C‖ * ‖E‖) := by ring
            _ ≤ K * (B₁ ^ 2 * B₀ ^ 2 * ‖η₁‖ * ‖η₂‖) := mul_le_mul_of_nonneg_left hle hK
            _ = K * (B₁ ^ 2 * B₀ ^ 2) * ‖η₁‖ * ‖η₂‖ := by ring)
      have hmul4 : ∀ {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ},
          0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → 0 ≤ x₄ →
          x₁ ≤ y₁ → x₂ ≤ y₂ → x₃ ≤ y₃ → x₄ ≤ y₄ →
          x₁ * x₂ * x₃ * x₄ ≤ y₁ * y₂ * y₃ * y₄ := fun hx1 hx2 hx3 hx4 h1 h2 h3 h4 =>
        mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hx2 (hx1.trans h1)) h3 hx3 (mul_nonneg (hx1.trans h1) (hx2.trans h2)))
          h4 hx4 (mul_nonneg (mul_nonneg (hx1.trans h1) (hx2.trans h2)) (hx3.trans h3))
      have ha1 := h2t (M'' η₁ η₂) M M M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hM2 η₁ η₂) hM0 hM0 hM0).trans_eq (by ring))
      have ha2 := h2t M (M'' η₁ η₂) M M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 (hM2 η₁ η₂) hM0 hM0).trans_eq (by ring))
      have ha3 := h2t M M (M'' η₁ η₂) M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 hM0 (hM2 η₁ η₂) hM0).trans_eq (by ring))
      have ha4 := h2t M M M (M'' η₁ η₂) ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 hM0 hM0 (hM2 η₁ η₂)).trans_eq (by ring))
      have hb1 := h11t (M' η₁) (M' η₂) M M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hM1 η₁) (hM1 η₂) hM0 hM0).trans_eq (by ring))
      have hb2 := h11t (M' η₁) M (M' η₂) M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hM1 η₁) hM0 (hM1 η₂) hM0).trans_eq (by ring))
      have hb3 := h11t (M' η₁) M M (M' η₂) ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hM1 η₁) hM0 hM0 (hM1 η₂)).trans_eq (by ring))
      have hb4 := h11t (M' η₂) (M' η₁) M M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hM1 η₂) (hM1 η₁) hM0 hM0).trans_eq (by ring))
      have hb5 := h11t M (M' η₁) (M' η₂) M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 (hM1 η₁) (hM1 η₂) hM0).trans_eq (by ring))
      have hb6 := h11t M (M' η₁) M (M' η₂) ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 (hM1 η₁) hM0 (hM1 η₂)).trans_eq (by ring))
      have hb7 := h11t (M' η₂) M (M' η₁) M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hM1 η₂) hM0 (hM1 η₁) hM0).trans_eq (by ring))
      have hb8 := h11t M (M' η₂) (M' η₁) M ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 (hM1 η₂) (hM1 η₁) hM0).trans_eq (by ring))
      have hb9 := h11t M M (M' η₁) (M' η₂) ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 hM0 (hM1 η₁) (hM1 η₂)).trans_eq (by ring))
      have hb10 := h11t (M' η₂) M M (M' η₁) ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hM1 η₂) hM0 hM0 (hM1 η₁)).trans_eq (by ring))
      have hb11 := h11t M (M' η₂) M (M' η₁) ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 (hM1 η₂) hM0 (hM1 η₁)).trans_eq (by ring))
      have hb12 := h11t M M (M' η₂) (M' η₁) ((hmul4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hM0 hM0 (hM1 η₂) (hM1 η₁)).trans_eq (by ring))
      have htriA : ‖Φ (M'' η₁ η₂) M M M + Φ M (M'' η₁ η₂) M M + Φ M M (M'' η₁ η₂) M + Φ M M M (M'' η₁ η₂)‖ ≤
          4 * (K * (B₂ * B₀ ^ 3) * ‖η₁‖ * ‖η₂‖) := by
        linarith [norm_add_le (Φ (M'' η₁ η₂) M M M + Φ M (M'' η₁ η₂) M M + Φ M M (M'' η₁ η₂) M) (Φ M M M (M'' η₁ η₂)),
          norm_add_le (Φ (M'' η₁ η₂) M M M + Φ M (M'' η₁ η₂) M M) (Φ M M (M'' η₁ η₂) M),
          norm_add_le (Φ (M'' η₁ η₂) M M M) (Φ M (M'' η₁ η₂) M M)]
      have htriB : ‖Φ (M' η₁) (M' η₂) M M + Φ (M' η₁) M (M' η₂) M + Φ (M' η₁) M M (M' η₂) +
          Φ (M' η₂) (M' η₁) M M + Φ M (M' η₁) (M' η₂) M + Φ M (M' η₁) M (M' η₂) +
          Φ (M' η₂) M (M' η₁) M + Φ M (M' η₂) (M' η₁) M + Φ M M (M' η₁) (M' η₂) +
          Φ (M' η₂) M M (M' η₁) + Φ M (M' η₂) M (M' η₁) + Φ M M (M' η₂) (M' η₁)‖ ≤
          12 * (K * (B₁ ^ 2 * B₀ ^ 2) * ‖η₁‖ * ‖η₂‖) := by
        have hsum12 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ : HsHead s h,
            ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁ + a₁₂‖ ≤
              ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ + ‖a₇‖ + ‖a₈‖ + ‖a₉‖ + ‖a₁₀‖ + ‖a₁₁‖ + ‖a₁₂‖ := by
          intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂
          linarith [norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ + a₁₁) a₁₂,
            norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀) a₁₁,
            norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉) a₁₀,
            norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) a₉,
            norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) a₈,
            norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) a₇,
            norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆,
            norm_add_le (a₁ + a₂ + a₃ + a₄) a₅,
            norm_add_le (a₁ + a₂ + a₃) a₄,
            norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
        exact (hsum12 _ _ _ _ _ _ _ _ _ _ _ _).trans (by linarith)
      exact (norm_add_le _ _).trans (by linarith)
  refine ⟨C_B, C_L, hCB_pos, hCL_pos, ?_, ?_⟩
  · -- Part 1: Uniform zero-`D`-loss ceilings on `order lam w.1`
    intro d hd J₀ J hJ₀ hJ εH εOcc nBar Q₀ h w hw ξ hξ
    have hDpos : 0 < 2 ^ d := Nat.two_pow_pos d
    obtain ⟨hQnorm, hbl⟩ := hblocks hd hJ₀ hJ εH εOcc nBar Q₀ h w.2.1 w.2.2 hξ
    have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 8) := by positivity
    by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
        chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
    · obtain ⟨hM0, hM1, hM2⟩ := hbl hcond
      have hc := habs_comb (C_raw * ((h : ℝ) + 1) ^ (4 * s + 8)) (by positivity)
        (rawFourCycleObs4 lam w.1 s h) (fun A B C E => hraw_bd hDpos h hw A B C E) _ _ _ hM0 hM1 hM2
      let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
      let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
      let Z := chartZLin hl hJ₀ hJ w.2.2 (unblocks sl Q_base) s h
      let M := unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)
      let M' (η : HsHead s h) := unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
      let M'' (η₁ η₂ : HsHead s h) := unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)
      let F4 := rawFourCycleObs4 lam w.1 s h
      refine ⟨?_, ?_, ?_⟩
      · have heq : sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ =
            F4 M M M M := by
          dsimp only [F4]; rw [rawFourCycleObs4_diag]; unfold sampleRawFourCycle permChartMatrix; dsimp only [M, Z, Q_base, sl]; rw [if_pos hcond]; rfl
        rw [heq]; refine hc.1.trans ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hCB0 hH_nn
      · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCB_pos.le hH_nn) fun η => ?_
        have heq : sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ η =
            F4 (M' η) M M M + F4 M (M' η) M M + F4 M M (M' η) M + F4 M M M (M' η) := by
          unfold sampleRawFourCycleDeriv1; rw [if_pos hcond]; rfl
        rw [heq]; refine (hc.2.1 η).trans ?_
        have h1 : C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * (4 * B₁ * B₀ ^ 3) ≤ C_B * ((h : ℝ) + 1) ^ (4 * s + 8) := by
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hCB1 hH_nn
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg η)
      · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCB_pos.le hH_nn) fun η₁ => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hCB_pos.le hH_nn) (norm_nonneg η₁)) fun η₂ => ?_
        have heq : sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ η₁ η₂ =
            (F4 (M'' η₁ η₂) M M M + F4 M (M'' η₁ η₂) M M + F4 M M (M'' η₁ η₂) M + F4 M M M (M'' η₁ η₂)) +
            (F4 (M' η₁) (M' η₂) M M + F4 (M' η₁) M (M' η₂) M + F4 (M' η₁) M M (M' η₂) +
             F4 (M' η₂) (M' η₁) M M + F4 M (M' η₁) (M' η₂) M + F4 M (M' η₁) M (M' η₂) +
             F4 (M' η₂) M (M' η₁) M + F4 M (M' η₂) (M' η₁) M + F4 M M (M' η₁) (M' η₂) +
             F4 (M' η₂) M M (M' η₁) + F4 M (M' η₂) M (M' η₁) + F4 M M (M' η₂) (M' η₁)) := by
          unfold sampleRawFourCycleDeriv2; rw [if_pos hcond]; rfl
        rw [heq]; refine (hc.2.2 η₁ η₂).trans ?_
        have h1 : C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) ≤
            C_B * ((h : ℝ) + 1) ^ (4 * s + 8) := by
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hCB2 hH_nn
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg η₁)) (norm_nonneg η₂)
    · refine ⟨?_, ?_, ?_⟩
      · have heq : sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ =
            rawFourCycleObs4 lam w.1 s h
              (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀)
              (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀)
              (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀)
              (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀) := by
          rw [rawFourCycleObs4_diag]; unfold sampleRawFourCycle permChartMatrix factoryBaseMat; dsimp only; rw [if_neg hcond]
        rw [heq]
        refine (hraw_bd hDpos h hw _ _ _ _).trans ?_
        have h4 : ‖factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀‖ ^ 4 ≤ max B₀ M₀ ^ 4 :=
          (pow_le_pow_left₀ (norm_nonneg _) hQnorm 4).trans (pow_le_pow_left₀ hM₀_nn (le_max_right _ _) 4)
        have hle : C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀‖ ^ 4 ≤
            C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * max B₀ M₀ ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
        calc C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖_‖ * ‖_‖ * ‖_‖ * ‖_‖
            = C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖_‖ ^ 4 :=
              (show ∀ c x : ℝ, c * x * x * x * x = c * x ^ 4 by intros; ring) _ _
          _ ≤ C_raw * ((h : ℝ) + 1) ^ (4 * s + 8) * max B₀ M₀ ^ 4 := hle
          _ ≤ C_B * ((h : ℝ) + 1) ^ (4 * s + 8) := by
              rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hCB0 hH_nn
      · have h0 : sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ = 0 := by
          unfold sampleRawFourCycleDeriv1; exact if_neg hcond
        rw [h0, norm_zero]; exact mul_nonneg hCB_pos.le hH_nn
      · have h0 : sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ = 0 := by
          unfold sampleRawFourCycleDeriv2; exact if_neg hcond
        rw [h0, ContinuousLinearMap.opNorm_zero]; exact mul_nonneg hCB_pos.le hH_nn
  · -- Part 2: Universal `ℓ²` comparison between `(X, uv)` and `(Y, uv)` on `order lam X ∧ order lam Y`
    intro d hd J₀ J hJ₀ hJ εH εOcc nBar Q₀ h X Y uv hX hY ξ hξ dXY
    have hDpos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hdXY_nn : 0 ≤ dXY := Real.sqrt_nonneg _
    have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 11) := by positivity
    obtain ⟨hQnorm, hbl⟩ := hblocks hd hJ₀ hJ εH εOcc nBar Q₀ h uv.1 uv.2 hξ
    let Φ_diff : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ →
        Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ → HsHead s h :=
      fun A B C E => rawFourCycleObs4 lam X s h A B C E - rawFourCycleObs4 lam Y s h A B C E
    have hΦ_diff : ∀ A B C E, ‖Φ_diff A B C E‖ ≤ C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY * ‖A‖ * ‖B‖ * ‖C‖ * ‖E‖ :=
      fun A B C E => hlip_bd hDpos h hX hY A B C E
    by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar uv.2 uv.1 Q₀ ∧
        chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star uv.2 uv.1
    · obtain ⟨hM0, hM1, hM2⟩ := hbl hcond
      have hc := habs_comb (C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY) (by positivity)
        Φ_diff hΦ_diff _ _ _ hM0 hM1 hM2
      let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ uv.2
      let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar uv.2 uv.1 Q₀
      let Z := chartZLin hl hJ₀ hJ uv.2 (unblocks sl Q_base) s h
      let M := unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)
      let M' (η : HsHead s h) := unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
      let M'' (η₁ η₂ : HsHead s h) := unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)
      refine ⟨?_, ?_, ?_⟩
      · have heq : sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ -
            sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ =
            Φ_diff M M M M := by
          dsimp only [Φ_diff]; rw [rawFourCycleObs4_diag, rawFourCycleObs4_diag]
          unfold sampleRawFourCycle permChartMatrix; dsimp only [M, Z, Q_base, sl]; rw [if_pos hcond]; rfl
        rw [heq]; refine hc.1.trans ?_
        have hhd : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := mul_nonneg hH_nn hdXY_nn
        calc C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY * max B₀ M₀ ^ 4
            = (C_lip * max B₀ M₀ ^ 4) * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) :=
              (show ∀ c hh d m : ℝ, c * hh * d * m = (c * m) * (hh * d) by intros; ring) _ _ _ _
          _ ≤ C_L * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) := mul_le_mul_of_nonneg_right hCL0 hhd
          _ = C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := (mul_assoc _ _ _).symm
      · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hCL_pos.le hH_nn) hdXY_nn) fun η => ?_
        have heq : (sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ -
            sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ) η =
            Φ_diff (M' η) M M M + Φ_diff M (M' η) M M + Φ_diff M M (M' η) M + Φ_diff M M M (M' η) := by
          simp only [ContinuousLinearMap.sub_apply, sampleRawFourCycleDeriv1, if_pos hcond,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Φ_diff]
          abel
        rw [heq]; refine (hc.2.1 η).trans ?_
        have hhd : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := mul_nonneg hH_nn hdXY_nn
        have h1 : C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY * (4 * B₁ * B₀ ^ 3) ≤
            C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := by
          calc _ = (C_lip * (4 * B₁ * B₀ ^ 3)) * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) :=
                (show ∀ c hh d m : ℝ, c * hh * d * m = (c * m) * (hh * d) by intros; ring) _ _ _ _
            _ ≤ C_L * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) := mul_le_mul_of_nonneg_right hCL1 hhd
            _ = C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := (mul_assoc _ _ _).symm
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg η)
      · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hCL_pos.le hH_nn) hdXY_nn) fun η₁ => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (mul_nonneg hCL_pos.le hH_nn) hdXY_nn) (norm_nonneg η₁)) fun η₂ => ?_
        have heq : (sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ -
            sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ) η₁ η₂ =
            (Φ_diff (M'' η₁ η₂) M M M + Φ_diff M (M'' η₁ η₂) M M + Φ_diff M M (M'' η₁ η₂) M + Φ_diff M M M (M'' η₁ η₂)) +
            (Φ_diff (M' η₁) (M' η₂) M M + Φ_diff (M' η₁) M (M' η₂) M + Φ_diff (M' η₁) M M (M' η₂) +
             Φ_diff (M' η₂) (M' η₁) M M + Φ_diff M (M' η₁) (M' η₂) M + Φ_diff M (M' η₁) M (M' η₂) +
             Φ_diff (M' η₂) M (M' η₁) M + Φ_diff M (M' η₂) (M' η₁) M + Φ_diff M M (M' η₁) (M' η₂) +
             Φ_diff (M' η₂) M M (M' η₁) + Φ_diff M (M' η₂) M (M' η₁) + Φ_diff M M (M' η₂) (M' η₁)) := by
          simp only [ContinuousLinearMap.sub_apply, sampleRawFourCycleDeriv2, if_pos hcond,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Φ_diff]
          abel
        rw [heq]; refine (hc.2.2 η₁ η₂).trans ?_
        have hhd : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := mul_nonneg hH_nn hdXY_nn
        have h1 : C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) ≤
            C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := by
          calc _ = (C_lip * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2)) * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) :=
                (show ∀ c hh d m : ℝ, c * hh * d * m = (c * m) * (hh * d) by intros; ring) _ _ _ _
            _ ≤ C_L * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) := mul_le_mul_of_nonneg_right hCL2 hhd
            _ = C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := (mul_assoc _ _ _).symm
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg η₁)) (norm_nonneg η₂)
    · refine ⟨?_, ?_, ?_⟩
      · have heq : sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ -
            sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ =
            Φ_diff (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar uv.2 uv.1 Q₀)
              (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar uv.2 uv.1 Q₀)
              (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar uv.2 uv.1 Q₀)
              (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar uv.2 uv.1 Q₀) := by
          dsimp only [Φ_diff]; rw [rawFourCycleObs4_diag, rawFourCycleObs4_diag]
          unfold sampleRawFourCycle permChartMatrix factoryBaseMat; dsimp only; rw [if_neg hcond]
        rw [heq]; refine (hΦ_diff _ _ _ _).trans ?_
        have h4 : ‖factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar uv.2 uv.1 Q₀‖ ^ 4 ≤ max B₀ M₀ ^ 4 :=
          (pow_le_pow_left₀ (norm_nonneg _) hQnorm 4).trans (pow_le_pow_left₀ hM₀_nn (le_max_right _ _) 4)
        have hhd : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := mul_nonneg hH_nn hdXY_nn
        calc C_lip * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY * ‖_‖ * ‖_‖ * ‖_‖ * ‖_‖
            = (C_lip * ‖_‖ ^ 4) * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) :=
              (show ∀ c hh d x : ℝ, c * hh * d * x * x * x * x = (c * x ^ 4) * (hh * d) by intros; ring) _ _ _ _
          _ ≤ (C_lip * max B₀ M₀ ^ 4) * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hClip_pos.le) hhd
          _ ≤ C_L * (((h : ℝ) + 1) ^ (4 * s + 11) * dXY) := mul_le_mul_of_nonneg_right hCL0 hhd
          _ = C_L * ((h : ℝ) + 1) ^ (4 * s + 11) * dXY := (mul_assoc _ _ _).symm
      · have h0X : sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ = 0 := by
          unfold sampleRawFourCycleDeriv1; exact if_neg hcond
        have h0Y : sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ = 0 := by
          unfold sampleRawFourCycleDeriv1; exact if_neg hcond
        rw [h0X, h0Y, _root_.sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hCL_pos.le hH_nn) hdXY_nn
      · have h0X : sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (X, uv) ξ = 0 := by
          unfold sampleRawFourCycleDeriv2; exact if_neg hcond
        have h0Y : sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (Y, uv) ξ = 0 := by
          unfold sampleRawFourCycleDeriv2; exact if_neg hcond
        rw [h0X, h0Y, _root_.sub_self, ContinuousLinearMap.opNorm_zero]; exact mul_nonneg (mul_nonneg hCL_pos.le hH_nn) hdXY_nn

/-- Clamped sample raw observable (measurable everywhere on `FactorySpace` and `=ᵐ` to `sampleRawFourCycle`). -/
def sampleRawFourCycleClamped {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) : HsHead s h :=
  sampleRawFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (clampWall lam w.1, w.2) ξ

/-- Clamped 1st derivative (measurable everywhere on `FactorySpace` and `=ᵐ` to `sampleRawFourCycleDeriv1`). -/
def sampleRawFourCycleDeriv1Clamped {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) : HsOp s h :=
  sampleRawFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (clampWall lam w.1, w.2) ξ

/-- Clamped 2nd derivative (measurable everywhere on `FactorySpace` and `=ᵐ` to `sampleRawFourCycleDeriv2`). -/
def sampleRawFourCycleDeriv2Clamped {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) :
    HsHead s h →L[ℝ] HsOp s h :=
  sampleRawFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (clampWall lam w.1, w.2) ξ

/-- Exact measurability of `sampleRawFourCycleClamped`, `Deriv1Clamped`, and `Deriv2Clamped` on `FactorySpace`. -/
theorem sampleRawFourCycleClamped_measurable {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (ξ : HsHead s h) :
    Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleRawFourCycleClamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) ∧
    Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleRawFourCycleDeriv1Clamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) ∧
    Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleRawFourCycleDeriv2Clamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) := by
  have hm0 : ∀ ξ₀ : HsHead s h, Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleRawFourCycleClamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ₀) := fun ξ₀ => by
    have hpm := permChartMatrix_measurable hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
      (fun _ => ξ₀.toSub.val) measurable_const
    have hpair : Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
        (w.1, permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
          (fun _ => ξ₀.toSub.val) w)) :=
      measurable_fst.prodMk hpm
    let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
          map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
          map_smul' := fun c u => by ext1; ext1; exact map_smul (hermCyclicProj h) c u }
    have hG_cont : ∀ a b : Fin (2 ^ d),
        Continuous (fun X : Fin (2 ^ d) → ℝ => nativeGKernel lam (clampWall lam X a) (clampWall lam X b)) := fun a b => by
      have hmap : Continuous (fun X : Fin (2 ^ d) → ℝ => (clampWall lam X a, clampWall lam X b)) :=
        ((continuous_apply a).comp (continuous_clampWall lam (2 ^ d))).prodMk
          ((continuous_apply b).comp (continuous_clampWall lam (2 ^ d)))
      refine (continuousOn_nativeGKernel_wall hl).comp_continuous hmap fun X => ?_
      exact ⟨clampInterval_mem (wall_pos hl).le (X a), clampInterval_mem (wall_pos hl).le (X b)⟩
    have hF_cont : Continuous (fun p : (Fin (2 ^ d) → ℝ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
        (HsHead.toSubEquiv s h).symm (rawFourCycleObs lam (clampWall lam p.1) h p.2)) := by
      refine projCLM.continuous.comp (continuous_pi fun m => ?_)
      unfold rawFourCycleCoord
      refine continuous_const.mul (continuous_finset_sum _ fun a _ =>
        continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun c _ =>
        continuous_finset_sum _ fun e _ => ?_)
      have hM : ∀ i j : Fin (2 ^ d), Continuous (fun p : (Fin (2 ^ d) → ℝ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ => p.2 i j) :=
        fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
      have hG4 : Continuous (fun p : (Fin (2 ^ d) → ℝ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
          ((nativeGKernel lam (clampWall lam p.1 a) (clampWall lam p.1 b) : ℝ) : ℂ) *
          ((nativeGKernel lam (clampWall lam p.1 b) (clampWall lam p.1 c) : ℝ) : ℂ) *
          ((nativeGKernel lam (clampWall lam p.1 c) (clampWall lam p.1 e) : ℝ) : ℂ) *
          ((nativeGKernel lam (clampWall lam p.1 e) (clampWall lam p.1 a) : ℝ) : ℂ)) :=
        (((Complex.continuous_ofReal.comp ((hG_cont a b).comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp ((hG_cont b c).comp continuous_fst))).mul
          (Complex.continuous_ofReal.comp ((hG_cont c e).comp continuous_fst))).mul
          (Complex.continuous_ofReal.comp ((hG_cont e a).comp continuous_fst))
      have hQ4 : Continuous (fun p : (Fin (2 ^ d) → ℝ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
          rawProfileTensor lam (clampWall lam p.1) (Pi.single m (1 : ℂ)) a b c e) := by
        unfold rawProfileTensor physicalEdgeTensor profileVal
        refine hG4.mul (continuous_finset_sum _ fun k _ => continuous_const.mul ?_)
        unfold orthoBasis4
        refine Complex.continuous_ofReal.comp (continuous_finset_prod _ fun j _ => ?_)
        have hcomp : Continuous (fun p : (Fin (2 ^ d) → ℝ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
            (![clampWall lam p.1 a, clampWall lam p.1 b, clampWall lam p.1 c, clampWall lam p.1 e] : Fin 4 → ℝ) j) := by
          fin_cases j
          · exact ((continuous_apply a).comp (continuous_clampWall lam (2 ^ d))).comp continuous_fst
          · exact ((continuous_apply b).comp (continuous_clampWall lam (2 ^ d))).comp continuous_fst
          · exact ((continuous_apply c).comp (continuous_clampWall lam (2 ^ d))).comp continuous_fst
          · exact ((continuous_apply e).comp (continuous_clampWall lam (2 ^ d))).comp continuous_fst
        exact (continuous_orthoQHermite hl (k.val j)).comp hcomp
      exact (((hQ4.mul (hM b a)).mul (hM c b)).mul (hM e c)).mul (hM a e)
    have hfun_eq : (fun w : FactorySpace (2 ^ d) J₀ =>
        sampleRawFourCycleClamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ₀) =
        (fun p : (Fin (2 ^ d) → ℝ) × Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
          (HsHead.toSubEquiv s h).symm (rawFourCycleObs lam (clampWall lam p.1) h p.2)) ∘
        (fun w : FactorySpace (2 ^ d) J₀ =>
          (w.1, permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ₀.toSub.val) w)) := by
      funext w
      unfold sampleRawFourCycleClamped sampleRawFourCycle
      congr 3
    rw [hfun_eq]
    exact hF_cont.measurable.comp hpair
  have hlift : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (F : FactorySpace (2 ^ d) J₀ → HsHead s h → E)
      (F' : FactorySpace (2 ^ d) J₀ → HsHead s h → (HsHead s h →L[ℝ] E)),
      (∀ x, Measurable (fun w => F w x)) →
      (∀ w x, HasFDerivAt (F w) (F' w x) x) →
      ∀ x, Measurable (fun w => F' w x) := by
    intro E _ _ _ _ _ _ F F' hFm hFd x
    let b := Module.finBasis ℝ (HsHead s h)
    let evalCLM : (Fin (Module.finrank ℝ (HsHead s h)) → E) →L[ℝ] (HsHead s h →L[ℝ] E) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => LinearMap.toContinuousLinearMap
            { toFun := fun y => ∑ i, (b.repr y i) • v i
              map_add' := fun u v => by simp [map_add, add_smul, Finset.sum_add_distrib]
              map_smul' := fun c u => by simp [map_smul, SemigroupAction.mul_smul, Finset.smul_sum] }
          map_add' := fun u v => by ext y; simp [smul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by ext y; simp [smul_comm _ c, Finset.smul_sum] }
    have heval : ∀ T : HsHead s h →L[ℝ] E, evalCLM (fun i => T (b i)) = T := fun T => by
      ext y; simp only [evalCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [← b.sum_repr y]
      rw [_root_.map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have hrew : (fun w => F' w x) = evalCLM ∘ fun w i => F' w x (b i) := funext fun w => (heval _).symm
    rw [hrew]
    refine evalCLM.continuous.measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (w : FactorySpace (2 ^ d) J₀) => ((n : ℝ) + 1) • (F w (x + ((n : ℝ) + 1)⁻¹ • b i) - F w x))
      (fun n => measurable_const.smul ((hFm _).sub (hFm _)))
      (tendsto_pi_nhds.mpr fun w => ?_)
    have hline : HasDerivAt (fun t : ℝ => x + t • b i) (b i) (0 : ℝ) := by
      simpa only [zero_add, one_smul] using (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (b i))
    have hFd0 : HasFDerivAt (F w) (F' w x) (x + (0 : ℝ) • b i) := by
      simpa only [zero_smul, add_zero] using hFd w x
    have hd1 : HasDerivAt (fun t : ℝ => F w (x + t • b i)) (F' w x (b i)) (0 : ℝ) :=
      hFd0.comp_hasDerivAt (0 : ℝ) hline
    have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall fun n => inv_ne_zero (by positivity)⟩
    exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd1).comp hseq).congr fun n => by
      simp only [Function.comp_apply, inv_inv, zero_smul, add_zero, zero_add]
  have hm1 : ∀ ξ₀ : HsHead s h, Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleRawFourCycleDeriv1Clamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ₀) :=
    hlift (sampleRawFourCycleClamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star)
      (sampleRawFourCycleDeriv1Clamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star)
      hm0 (fun w x => hasFDerivAt_sampleRawFourCycle hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star _ x)
  have hm2 : ∀ ξ₀ : HsHead s h, Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleRawFourCycleDeriv2Clamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ₀) :=
    hlift (sampleRawFourCycleDeriv1Clamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star)
      (sampleRawFourCycleDeriv2Clamped hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star)
      hm1 (fun w x => hasFDerivAt_sampleRawFourCycleDeriv1 hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star _ x)
  exact ⟨hm0 ξ, hm1 ξ, hm2 ξ⟩

/-- Inner fiber product probability measure (Haar blocks × interchange permutation) on the complement of `X`. -/
def effInnerMeasure {lam : ℝ} (hl : 0 < lam) (c : ℝ) (L : ComplexLaboratory lam) (i : ℕ) :
    Measure ((Fin (effJ0 hl c L i) → Matrix.unitaryGroup (Fin (2 ^ L.N i / effJ0 hl c L i)) ℂ) × Equiv.Perm (Fin (2 ^ L.N i))) :=
  (Measure.pi fun _ : Fin (effJ0 hl c L i) => frameHaar (I := Fin (2 ^ L.N i / effJ0 hl c L i))).prod
    (interchangeMeasure (2 ^ L.N i)
      (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
      (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))

theorem effInnerMeasure_isProbability {lam : ℝ} (hl : 0 < lam) (c : ℝ) (L : ComplexLaboratory lam) (i : ℕ) :
    IsProbabilityMeasure (effInnerMeasure hl c L i) := by
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin (effJ0 hl c L i) => frameHaar (I := Fin (2 ^ L.N i / effJ0 hl c L i))) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (interchangeMeasure (2 ^ L.N i)
      (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
      (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i))) :=
    interchangeMeasure_isProbability (physicalInterchangeRate_nonneg _ _) _
  unfold effInnerMeasure; infer_instance

theorem effFactoryMeasure_eq_prod {lam : ℝ} (hl : 0 < lam) (c : ℝ) (L : ComplexLaboratory lam) (i : ℕ) :
    effFactoryMeasure hl c L i = (law lam (2 ^ L.N i)).prod (effInnerMeasure hl c L i) := rfl

/-- Almost-everywhere wall order `order lam w.1` under `effFactoryMeasure`. -/
theorem ae_order_effFactoryMeasure {lam : ℝ} (hl : 0 < lam) (c : ℝ) (L : ComplexLaboratory lam)
    {i : ℕ} (hN1 : 1 ≤ L.N i) :
    ∀ᵐ w ∂effFactoryMeasure hl c L i, order lam w.1 := by
  haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
  haveI : SFinite (effInnerMeasure hl c L i) := inferInstance
  have hD2 : 2 ≤ 2 ^ L.N i := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L.N i := Nat.pow_le_pow_right (by norm_num) hN1
  haveI : IsProbabilityMeasure (law lam (2 ^ L.N i)) := WallInverse.probability hl hD2
  rw [effFactoryMeasure_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (WallInverse.inside lam (2 ^ L.N i))

/-- Actual conditional raw observable `g_D(X, ξ) = D⁻¹ E[N_4(·; ξ) | X]` (averaged over Haar frames & permutation). -/
def condRawFourCycle {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ)
    (X : Fin (2 ^ L.N i) → ℝ) (ξ : HsHead s (hSeq i)) : HsHead s (hSeq i) :=
  ∫ uv, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ
    ∂effInnerMeasure hl c L i

/-- Actual conditional raw derivative `G_D(X, ξ) = D_ξ g_D(X, ξ)` on the full physical observable. -/
def condRawFourCycleDeriv1 {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ)
    (X : Fin (2 ^ L.N i) → ℝ) (ξ : HsHead s (hSeq i)) : HsOp s (hSeq i) :=
  ∫ uv, sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ
    ∂effInnerMeasure hl c L i

/-- Actual conditional raw 2nd derivative `D_ξ G_D(X, ξ) = D_ξ² g_D(X, ξ)` on the full physical observable. -/
def condRawFourCycleDeriv2 {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ)
    (X : Fin (2 ^ L.N i) → ℝ) (ξ : HsHead s (hSeq i)) : HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i) :=
  ∫ uv, sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ
    ∂effInnerMeasure hl c L i

/-- **Full Physical Centered Mean Map `F_D^phys(ξ) = D⁻¹ E[N_4(·; ξ)] - m_h - D⁻² c_λ`:**
evaluates the actual raw-coordinate observable `sampleRawFourCycle` on `effFactoryMeasure` (retaining
all failed branches, the all-`D` prefix, and the independently specified target `c_target`). -/
def physRawMeanMap {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ)
    (c_target : ∀ i, HsHead s (hSeq i)) (i : ℕ) (ξ : HsHead s (hSeq i)) : HsHead s (hSeq i) :=
  (∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
    ∂effFactoryMeasure hl c L i) -
  (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) -
  (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i

/-- Exact 1st Fréchet derivative `DF_D^phys(ξ)` of `physRawMeanMap`. -/
def physRawMeanMapDeriv1 {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ) (ξ : HsHead s (hSeq i)) : HsOp s (hSeq i) :=
  ∫ w, sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
    ∂effFactoryMeasure hl c L i

/-- Exact 2nd Fréchet derivative `D²F_D^phys(ξ)` of `physRawMeanMap`. -/
def physRawMeanMapDeriv2 {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ) (ξ : HsHead s (hSeq i)) :
    HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i) :=
  ∫ w, sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
    ∂effFactoryMeasure hl c L i

/-- Exact 1st- and 2nd-order Bochner `HasFDerivAt` for `physRawMeanMap`, `physRawMeanMapDeriv1`,
and fiberwise `condRawFourCycle`/`condRawFourCycleDeriv1` on `Metric.ball 0 (chartFixedRadius A_star G_star)`,
plus exact Fubini conditioning and `AEStronglyMeasurable` for both `g_D(X, ξ)` and `G_D(X, ξ)`. -/
theorem physRawMeanMap_c2_and_fubini {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ) {A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star)
    (c_target : ∀ i, HsHead s (hSeq i)) {i : ℕ} (hN1 : 1 ≤ L.N i) {ξ₀ : HsHead s (hSeq i)}
    (hξ₀ : ξ₀ ∈ Metric.ball (0 : HsHead s (hSeq i)) (chartFixedRadius A_star G_star)) :
    HasFDerivAt (physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i)
      (physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ₀) ξ₀ ∧
    HasFDerivAt (physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i)
      (physRawMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ₀) ξ₀ ∧
    physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ₀ =
      ∫ X, condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ₀ ∂law lam (2 ^ L.N i) ∧
    AEStronglyMeasurable (fun X => condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ₀)
      (law lam (2 ^ L.N i)) ∧
    physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i ξ₀ =
      (∫ X, condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ₀ ∂law lam (2 ^ L.N i)) -
        (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) -
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i ∧
    AEStronglyMeasurable (fun X => condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ₀)
      (law lam (2 ^ L.N i)) ∧
    (∀ X : Fin (2 ^ L.N i) → ℝ, order lam X →
      HasFDerivAt (condRawFourCycle (c := c) hl L s hSeq A_star G_star i X)
        (condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ₀) ξ₀ ∧
      HasFDerivAt (condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X)
        (condRawFourCycleDeriv2 (c := c) hl L s hSeq A_star G_star i X ξ₀) ξ₀) := by
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
  haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
  have hD2 : 2 ≤ 2 ^ L.N i := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L.N i := Nat.pow_le_pow_right (by norm_num) hN1
  haveI : IsProbabilityMeasure (law lam (2 ^ L.N i)) := WallInverse.probability hl hD2
  have hMbar_nn : 0 ≤ selectedMbar lam := le_trans zero_le_one (selectedMbar_ge_one lam)
  obtain ⟨C_B, _, _, _, hCB, _⟩ := sampleRawFourCycle_wall_bounds hl hs hMbar_nn hA hG
  let r := chartFixedRadius A_star G_star
  let B : ℝ := C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)
  have hmem : Metric.ball (0 : HsHead s (hSeq i)) r ∈ 𝓝 ξ₀ := Metric.isOpen_ball.mem_nhds hξ₀
  have hξ₀_le : ‖ξ₀‖ ≤ r := by
    have h1 := Metric.mem_ball.mp hξ₀; rw [dist_zero_right] at h1; exact h1.le
  have hae_ord : ∀ᵐ w ∂effFactoryMeasure hl c L i, order lam w.1 := ae_order_effFactoryMeasure hl c L hN1
  have haesm0 : ∀ ξ : HsHead s (hSeq i), AEStronglyMeasurable
      (fun w => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (effFactoryMeasure hl c L i) := fun ξ =>
    (sampleRawFourCycleClamped_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star ξ).1.aestronglyMeasurable.congr
      (hae_ord.mono fun w hw => by dsimp only; unfold sampleRawFourCycleClamped; rw [clampWall_eq_self hw])
  have haesm1 : ∀ ξ : HsHead s (hSeq i), AEStronglyMeasurable
      (fun w => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (effFactoryMeasure hl c L i) := fun ξ =>
    (sampleRawFourCycleClamped_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star ξ).2.1.aestronglyMeasurable.congr
      (hae_ord.mono fun w hw => by dsimp only; unfold sampleRawFourCycleDeriv1Clamped; rw [clampWall_eq_self hw])
  have haesm2 : ∀ ξ : HsHead s (hSeq i), AEStronglyMeasurable
      (fun w => sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (effFactoryMeasure hl c L i) := fun ξ =>
    (sampleRawFourCycleClamped_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star ξ).2.2.aestronglyMeasurable.congr
      (hae_ord.mono fun w hw => by dsimp only; unfold sampleRawFourCycleDeriv2Clamped; rw [clampWall_eq_self hw])
  have hd1 : HasFDerivAt (physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i)
      (physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ₀) ξ₀ := by
    have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := effFactoryMeasure hl c L i)
      (F := fun ξ w => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (F' := fun ξ w => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (bound := fun _ => B) hmem
      (Eventually.of_forall haesm0)
      (Integrable.of_bound (haesm0 ξ₀) B (hae_ord.mono fun w hw => (hCB hN1 _ _ _ _ _ _ (hSeq i) w hw hξ₀_le).1))
      (haesm1 ξ₀)
      (hae_ord.mono fun w hw ξ hξ => by
        have hle : ‖ξ‖ ≤ r := by have h1 := Metric.mem_ball.mp hξ; rw [dist_zero_right] at h1; exact h1.le
        exact (hCB hN1 _ _ _ _ _ _ (hSeq i) w hw hle).2.1)
      (integrable_const B)
      (ae_of_all _ fun w ξ _ => hasFDerivAt_sampleRawFourCycle hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star w ξ)
    have hconst := (hint.sub (hasFDerivAt_const ((HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0)) ξ₀)).sub
      (hasFDerivAt_const ((((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i) ξ₀)
    simpa only [physRawMeanMap, physRawMeanMapDeriv1, sub_zero] using hconst
  have hd2 : HasFDerivAt (physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i)
      (physRawMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ₀) ξ₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := effFactoryMeasure hl c L i)
      (F := fun ξ w => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (F' := fun ξ w => sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (bound := fun _ => B) hmem
      (Eventually.of_forall haesm1)
      (Integrable.of_bound (haesm1 ξ₀) B (hae_ord.mono fun w hw => (hCB hN1 _ _ _ _ _ _ (hSeq i) w hw hξ₀_le).2.1))
      (haesm2 ξ₀)
      (hae_ord.mono fun w hw ξ hξ => by
        have hle : ‖ξ‖ ≤ r := by have h1 := Metric.mem_ball.mp hξ; rw [dist_zero_right] at h1; exact h1.le
        exact (hCB hN1 _ _ _ _ _ _ (hSeq i) w hw hle).2.2)
      (integrable_const B)
      (ae_of_all _ fun w ξ _ => hasFDerivAt_sampleRawFourCycleDeriv1 hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star w ξ)
  have hfub : physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ₀ =
      ∫ X, condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ₀ ∂law lam (2 ^ L.N i) := by
    have hint1 : Integrable (fun w => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ₀)
        ((law lam (2 ^ L.N i)).prod (effInnerMeasure hl c L i)) :=
      Integrable.of_bound (haesm1 ξ₀) B (hae_ord.mono fun w hw => (hCB hN1 _ _ _ _ _ _ (hSeq i) w hw hξ₀_le).2.1)
    simpa [physRawMeanMapDeriv1, condRawFourCycleDeriv1, effFactoryMeasure_eq_prod] using integral_prod _ hint1
  have hcond_aesm : AEStronglyMeasurable (fun X => condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ₀)
      (law lam (2 ^ L.N i)) := by
    have hsm_cl : StronglyMeasurable (fun w => sampleRawFourCycleDeriv1Clamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ₀) :=
      (sampleRawFourCycleClamped_measurable hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ₀).2.1.stronglyMeasurable
    have hsm_int : StronglyMeasurable (fun X => ∫ uv,
        sampleRawFourCycleDeriv1Clamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ₀
        ∂effInnerMeasure hl c L i) :=
      hsm_cl.integral_prod_right'
    refine hsm_int.aestronglyMeasurable.congr ((WallInverse.inside lam (2 ^ L.N i)).mono fun X hX => ?_)
    unfold condRawFourCycleDeriv1 sampleRawFourCycleDeriv1Clamped
    refine integral_congr_ae (ae_of_all _ fun uv => ?_)
    dsimp only; rw [clampWall_eq_self hX]
  have hfub0 : physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i ξ₀ =
      (∫ X, condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ₀ ∂law lam (2 ^ L.N i)) -
        (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) -
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i := by
    have hint0 : Integrable (fun w => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ₀)
        ((law lam (2 ^ L.N i)).prod (effInnerMeasure hl c L i)) :=
      Integrable.of_bound (haesm0 ξ₀) B (hae_ord.mono fun w hw => (hCB hN1 _ _ _ _ _ _ (hSeq i) w hw hξ₀_le).1)
    unfold physRawMeanMap condRawFourCycle
    rw [effFactoryMeasure_eq_prod, integral_prod _ hint0]
  have hcond_aesm0 : AEStronglyMeasurable (fun X => condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ₀)
      (law lam (2 ^ L.N i)) := by
    have hsm_cl : StronglyMeasurable (fun w => sampleRawFourCycleClamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ₀) :=
      (sampleRawFourCycleClamped_measurable hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ₀).1.stronglyMeasurable
    have hsm_int : StronglyMeasurable (fun X => ∫ uv,
        sampleRawFourCycleClamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ₀
        ∂effInnerMeasure hl c L i) :=
      hsm_cl.integral_prod_right'
    refine hsm_int.aestronglyMeasurable.congr ((WallInverse.inside lam (2 ^ L.N i)).mono fun X hX => ?_)
    unfold condRawFourCycle sampleRawFourCycleClamped
    refine integral_congr_ae (ae_of_all _ fun uv => ?_)
    dsimp only; rw [clampWall_eq_self hX]
  have hfib_c2 : ∀ X : Fin (2 ^ L.N i) → ℝ, order lam X →
      HasFDerivAt (condRawFourCycle (c := c) hl L s hSeq A_star G_star i X)
        (condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ₀) ξ₀ ∧
      HasFDerivAt (condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X)
        (condRawFourCycleDeriv2 (c := c) hl L s hSeq A_star G_star i X ξ₀) ξ₀ := fun X hX => by
    have hfm0 : ∀ ξ : HsHead s (hSeq i), AEStronglyMeasurable
        (fun uv => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
        (effInnerMeasure hl c L i) := fun ξ =>
      ((sampleRawFourCycleClamped_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star ξ).1.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (ae_of_all _ fun uv => by dsimp only [Function.comp_apply]; unfold sampleRawFourCycleClamped; rw [clampWall_eq_self hX]; rfl)
    have hfm1 : ∀ ξ : HsHead s (hSeq i), AEStronglyMeasurable
        (fun uv => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
        (effInnerMeasure hl c L i) := fun ξ =>
      ((sampleRawFourCycleClamped_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star ξ).2.1.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (ae_of_all _ fun uv => by dsimp only [Function.comp_apply]; unfold sampleRawFourCycleDeriv1Clamped; rw [clampWall_eq_self hX]; rfl)
    have hfm2 : ∀ ξ : HsHead s (hSeq i), AEStronglyMeasurable
        (fun uv => sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
        (effInnerMeasure hl c L i) := fun ξ =>
      ((sampleRawFourCycleClamped_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star ξ).2.2.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (ae_of_all _ fun uv => by dsimp only [Function.comp_apply]; unfold sampleRawFourCycleDeriv2Clamped; rw [clampWall_eq_self hX]; rfl)
    refine ⟨?_, ?_⟩
    · exact hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := effInnerMeasure hl c L i)
        (F := fun ξ uv => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
        (F' := fun ξ uv => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
        (bound := fun _ => B) hmem
        (Eventually.of_forall hfm0)
        (Integrable.of_bound (hfm0 ξ₀) B (ae_of_all _ fun uv =>
          (hCB hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (X, uv) hX hξ₀_le).1))
        (hfm1 ξ₀)
        (ae_of_all _ fun uv ξ hξ => by
          have hle : ‖ξ‖ ≤ r := by have h1 := Metric.mem_ball.mp hξ; rw [dist_zero_right] at h1; exact h1.le
          exact (hCB hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (X, uv) hX hle).2.1)
        (integrable_const B)
        (ae_of_all _ fun uv ξ _ => hasFDerivAt_sampleRawFourCycle hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
    · exact hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := effInnerMeasure hl c L i)
        (F := fun ξ uv => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
        (F' := fun ξ uv => sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
        (bound := fun _ => B) hmem
        (Eventually.of_forall hfm1)
        (Integrable.of_bound (hfm1 ξ₀) B (ae_of_all _ fun uv =>
          (hCB hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (X, uv) hX hξ₀_le).2.1))
        (hfm2 ξ₀)
        (ae_of_all _ fun uv ξ hξ => by
          have hle : ‖ξ‖ ≤ r := by have h1 := Metric.mem_ball.mp hξ; rw [dist_zero_right] at h1; exact h1.le
          exact (hCB hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (X, uv) hX hle).2.2)
        (integrable_const B)
        (ae_of_all _ fun uv ξ _ => hasFDerivAt_sampleRawFourCycleDeriv1 hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (X, uv) ξ)
  exact ⟨hd1, hd2, hfub, hcond_aesm, hfub0, hcond_aesm0, hfib_c2⟩

/-- Elementary super-polylogarithmic decay: for EVERY polynomial exponent `p : ℕ` and every `c > 0`,
`((hSeq i : ℝ) + 1) ^ p * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ)) → 0` along any sublogarithmic head schedule. -/
theorem effJ_rpow_neg_two_thirds_mul_poly_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0))
    (p : ℕ) :
    Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ p * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hlog_top : Tendsto (fun i => Real.log (D i : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hDr_top
  -- First show `(log t)^2 / t → 0` and `t / log t → ∞` as `t → ∞`, hence `p * log t - 8 * c * t / log t → -∞`!
  have hlog2_div : Tendsto (fun t : ℝ => (Real.log t) ^ 2 / t) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun t : ℝ => Real.log t / t ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hsq : Tendsto (fun t : ℝ => (Real.log t / t ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using hhalf.pow 2
    refine hsq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
    rw [div_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ht.le]
    norm_num
  have ht_div_log : Tendsto (fun t : ℝ => t / Real.log t) atTop atTop := by
    have hinv : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero,
        (eventually_gt_atTop (1 : ℝ)).mono fun t ht => div_pos (Real.log_pos ht) (zero_lt_one.trans ht)⟩
    exact (tendsto_inv_nhdsGT_zero.comp hinv).congr fun t => by simp [inv_div]
  have hexp_neg : Tendsto (fun t : ℝ => Real.exp ((p : ℝ) * Real.log t - 8 * c * (t / Real.log t))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hcoeff : Tendsto (fun t : ℝ => (p : ℝ) * ((Real.log t) ^ 2 / t) - 8 * c) atTop (𝓝 (-(8 * c))) := by
      simpa using (hlog2_div.const_mul (p : ℝ)).sub_const (8 * c)
    have hprod := Filter.Tendsto.atTop_mul_neg (show -(8 * c) < 0 by linarith) ht_div_log hcoeff
    refine hprod.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht => ?_)
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have ht_ne : t ≠ 0 := (zero_lt_one.trans ht).ne'
    field_simp [hlog_ne, ht_ne]
  have hdom : Tendsto (fun i => Real.exp ((p : ℝ) * Real.log (Real.log (D i : ℝ)) -
      8 * c * (Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))))) atTop (𝓝 0) :=
    hexp_neg.comp hlog_top
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hdom
  filter_upwards [prefixReady_eventually hl hc L,
    hlog_top.eventually (eventually_gt_atTop (Real.exp 2)),
    hsub.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with i hpr hlog_gt hsub_lt
  have ht_gt2 : (2 : ℝ) < Real.log (D i : ℝ) := by
    have : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  have ht_pos : 0 < Real.log (D i : ℝ) := by linarith
  have hlogt_pos : 0 < Real.log (Real.log (D i : ℝ)) := Real.log_pos (by linarith)
  have hh_le : (hSeq i : ℝ) + 1 ≤ Real.log (D i : ℝ) := by
    have h1 : (hSeq i : ℝ) / Real.log (D i : ℝ) < 1 / 2 := hsub_lt
    have h2 : (hSeq i : ℝ) < (1 / 2) * Real.log (D i : ℝ) := (div_lt_iff₀ ht_pos).mp h1
    linarith
  have hJ_ge : Real.exp (12 * c * (Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)))) ≤ (effJ hl c L i : ℝ) := by
    unfold effJ; rw [if_pos hpr]; unfold slotsAt
    have hJ0_ge1 : (1 : ℝ) ≤ (2 ^ selectedStage hl L i : ℕ) := by
      exact_mod_cast Nat.two_pow_pos (selectedStage hl L i)
    have hceil1 : 12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)) ≤
        (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hceil2 : c * (12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))) / Real.log 2 ≤
        (⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ : ℝ) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hceil1 hc.le) (Real.log_pos one_lt_two).le).trans
        (Nat.le_ceil _)
    have hexp_le : Real.exp (12 * c * (Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)))) ≤
        (2 : ℝ) ^ ⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ := by
      rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hmul := (div_le_iff₀ hlog2).mp hceil2
      linarith [show Real.log 2 * (⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ : ℝ) =
        (⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ : ℝ) * Real.log 2 by ring,
        show c * (12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))) =
          12 * c * (Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))) by ring]
    push_cast
    have hJ0_ge1' : (1 : ℝ) ≤ (2 : ℝ) ^ selectedStage hl L i := by
      exact_mod_cast Nat.two_pow_pos (selectedStage hl L i)
    have hexp_le' : Real.exp (12 * c * (Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)))) ≤
        (2 : ℝ) ^ ⌈c * (⌈12 * Real.log ((2 : ℝ) ^ L.N i) / Real.log (Real.log ((2 : ℝ) ^ L.N i))⌉₊ : ℝ) / Real.log 2⌉₊ := by
      simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using hexp_le
    exact hexp_le'.trans (by
      calc (2 : ℝ) ^ ⌈c * (⌈12 * Real.log ((2 : ℝ) ^ L.N i) / Real.log (Real.log ((2 : ℝ) ^ L.N i))⌉₊ : ℝ) / Real.log 2⌉₊
          = 1 * (2 : ℝ) ^ ⌈c * (⌈12 * Real.log ((2 : ℝ) ^ L.N i) / Real.log (Real.log ((2 : ℝ) ^ L.N i))⌉₊ : ℝ) / Real.log 2⌉₊ := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ selectedStage hl L i *
              (2 : ℝ) ^ ⌈c * (⌈12 * Real.log ((2 : ℝ) ^ L.N i) / Real.log (Real.log ((2 : ℝ) ^ L.N i))⌉₊ : ℝ) / Real.log 2⌉₊ :=
            mul_le_mul_of_nonneg_right hJ0_ge1' (by positivity))
  have hJ_rpow : (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ)) ≤
      Real.exp (-(8 * c * (Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))))) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hJ_ge (by norm_num : (-(2 / 3 : ℝ)) ≤ 0)
    rw [← Real.exp_mul] at h1
    exact h1.trans_eq (congrArg Real.exp (by ring))
  have hh_rpow : ((hSeq i : ℝ) + 1) ^ p ≤ Real.exp ((p : ℝ) * Real.log (Real.log (D i : ℝ))) := by
    have h1 : ((hSeq i : ℝ) + 1) ^ p ≤ (Real.log (D i : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) hh_le p
    rw [← Real.rpow_natCast (Real.log (D i : ℝ)) p, Real.rpow_def_of_pos ht_pos] at h1
    exact h1.trans_eq (congrArg Real.exp (by ring))
  calc ((hSeq i : ℝ) + 1) ^ p * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ))
      ≤ Real.exp ((p : ℝ) * Real.log (Real.log (D i : ℝ))) *
        Real.exp (-(8 * c * (Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))))) :=
        mul_le_mul hh_rpow hJ_rpow (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((p : ℝ) * Real.log (Real.log (D i : ℝ)) -
        8 * c * (Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)))) := by
        rw [← Real.exp_add, sub_eq_add_neg]

/-- **Uniform-on-Ball Physical-vs-Cell Comparison (`k = 0, 1, 2`) and Exact `D^{-1 + δ + o(1)}` Raw Sensitivity:**
for ANY `0 < δ < 1 / 2`, there exist explicit vanishing envelopes `ε_cell, η_raw : ℕ → ℝ` with
`ε_cell → 0` and `((hSeq i : ℝ) + 1) * η_raw i → 0` (at rate `D^{-1 + δ + o(1)}` for `η_raw`) such that
eventually in `i`, for EVERY `ξ : HsHead s (hSeq i)` with `‖ξ‖ ≤ chartFixedRadius A_star G_star`:
1. `‖(physRawMeanMap ... c_target i ξ + ((2^L.N i : ℝ)⁻¹ ^ 2) • c_target i) - physMeanMap ... i ξ‖ ≤ ε_cell i`,
2. `‖physRawMeanMapDeriv1 ... i ξ - physMeanMapDeriv1 ... i ξ‖ ≤ ε_cell i`,
3. `‖physRawMeanMapDeriv2 ... i ξ - physMeanMapDeriv2 ... i ξ‖ ≤ ε_cell i`,
4. For EVERY `X : Fin (2 ^ L.N i) → ℝ` with `order lam X ∧ X ∉ rareParam hl δ (2 ^ L.N i)`:
   `‖condRawFourCycleDeriv1 ... i X ξ - physRawMeanMapDeriv1 ... i ξ‖ ≤ η_raw i`. -/
theorem physRawMeanMap_cell_comparison_and_sensitivity (bey : BohrBeyRigidity.BeyTheorem24)
    {lam c δ : ℝ} (hl : 0 < lam) (hc : 0 < c) (hδ0 : 0 < δ) (hδlt : δ < 1 / 2)
    (L : ComplexLaboratory lam) {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0))
    {A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star)
    (c_target : ∀ i, HsHead s (hSeq i)) :
    ∃ (ε_cell η_raw : ℕ → ℝ),
      (∀ i, 0 ≤ ε_cell i) ∧ (∀ i, 0 ≤ η_raw i) ∧
      Tendsto ε_cell atTop (𝓝 0) ∧
      Tendsto (fun i => ((hSeq i : ℝ) + 1) * η_raw i) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) ^ (1 - δ - ε) * ((hSeq i : ℝ) + 1) * η_raw i) atTop (𝓝 0)) ∧
      ∀ᶠ i in atTop,
        ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ chartFixedRadius A_star G_star →
          ‖(physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i ξ +
              (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i) -
            physMeanMap (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ ε_cell i ∧
          ‖physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ -
            physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ ε_cell i ∧
          ‖physRawMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ -
            physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ ε_cell i ∧
          (∀ X : Fin (2 ^ L.N i) → ℝ, order lam X → X ∉ rareParam hl δ (2 ^ L.N i) →
            ‖condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ -
              (∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
                ∂effFactoryMeasure hl c L i)‖ ≤ η_raw i ∧
            ‖condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ -
              physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ η_raw i) := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  let D' (i : ℕ) : ℕ := max 2 (D i)
  have hD'eq : ∀ᶠ i in atTop, D' i = D i :=
    (hD_top.eventually_ge_atTop 2).mono fun i hi => max_eq_right hi
  have hD'lim : Tendsto D' atTop atTop := by
    rw [tendsto_atTop_atTop] at hD_top ⊢
    intro b; obtain ⟨N, hN⟩ := hD_top b
    exact ⟨N, fun i hi => (hN i hi).trans (le_max_right _ _)⟩
  obtain ⟨cRig, hcRig, hTail⟩ := ranked_tail_param bey hl hδ0 hδlt D' (fun _ => le_max_left 2 _) hD'lim
  have hMbar_nn : 0 ≤ selectedMbar lam := le_trans zero_le_one (selectedMbar_ge_one lam)
  obtain ⟨C_B, C_L, hCB_pos, hCL_pos, hCB_raw, hCL_raw⟩ := sampleRawFourCycle_wall_bounds hl hs hMbar_nn hA hG
  obtain ⟨C_Bc, hCBc_pos, hCB_cell⟩ := sampleFourCycle_uniform_bounds hl hs hMbar_nn hA hG
  have hqw_nn : 0 ≤ quantileWidthConst hl := by
    have h0 := coarseMeshDiam_nonneg hl Nat.zero_lt_one
    have h1 := coarseMeshDiam_le hl Nat.zero_lt_one
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact h0.trans h1
  let B_tot : ℝ := C_B + C_Bc
  let η_raw (i : ℕ) : ℝ :=
    2 * C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ) +
    2 * C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))
  let ε_cell (i : ℕ) : ℝ :=
    C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) *
      (Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ) + quantileWidthConst hl * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ))) +
    B_tot * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))
  have hη_nn : ∀ i, 0 ≤ η_raw i := fun i => by dsimp only [η_raw]; positivity
  have hε_nn : ∀ i, 0 ≤ ε_cell i := fun i => by dsimp only [ε_cell, B_tot]; positivity
  -- Prove both limits `((hSeq i) + 1) * η_raw i → 0` and `ε_cell i → 0`!
  have hpoly_D : ∀ (p : ℕ), Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ p * (D i : ℝ) ^ (-1 + δ)) atTop (𝓝 0) := fun p => by
    have h1 := sublog_exp_mul_rpow_tendsto_zero hD_top hsub le_rfl (show (0 : ℝ) < 1 - δ by linarith) p
    refine h1.congr fun i => ?_
    simp only [one_pow, mul_one, show -(1 - δ) = -1 + δ by ring]
  have hpoly_tail : ∀ (p : ℕ), Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ p *
      (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := fun p => by
    have hA := sublog_exp_mul_rpow_tendsto_zero hD_top hsub le_rfl one_pos p
    have hB := ward_rank_exponential_tail_tendsto hcRig 2 hD'lim
    have hAB : Tendsto (fun i => 2 * ((((hSeq i : ℝ) + 1) ^ p * (1 : ℝ) ^ (hSeq i) * (D i : ℝ) ^ (-1 : ℝ)) *
        ((D' i : ℝ) ^ (2 : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
      simpa [mul_zero] using (hA.mul hB).const_mul 2
    refine hAB.congr' ?_
    filter_upwards [hD'eq, hD_top.eventually_ge_atTop 2] with i heq hD2
    have hD0 : (0 : ℝ) < (D i : ℝ) := by positivity
    rw [heq]; simp only [one_pow, mul_one]
    have hpow : (D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (2 : ℝ) = (D i : ℝ) := by
      rw [← Real.rpow_add hD0]; norm_num
    calc 2 * (((hSeq i : ℝ) + 1) ^ p * (D i : ℝ) ^ (-1 : ℝ) * ((D i : ℝ) ^ (2 : ℝ) * Real.exp (-(D i : ℝ) ^ cRig)))
        = ((hSeq i : ℝ) + 1) ^ p * (2 * (((D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (2 : ℝ)) * Real.exp (-(D i : ℝ) ^ cRig))) := by ring
      _ = ((hSeq i : ℝ) + 1) ^ p * (2 * ((D i : ℝ) * Real.exp (-(D i : ℝ) ^ cRig))) := by rw [hpow]
  have hη_lim : Tendsto (fun i => ((hSeq i : ℝ) + 1) * η_raw i) atTop (𝓝 0) := by
    have h1 := (hpoly_D (4 * s + 12)).const_mul (2 * C_L * Real.sqrt 6)
    have h2 := (hpoly_tail (4 * s + 9)).const_mul (2 * C_B)
    have hsum : Tendsto (fun i => 2 * C_L * Real.sqrt 6 * (((hSeq i : ℝ) + 1) ^ (4 * s + 12) * (D i : ℝ) ^ (-1 + δ)) +
        2 * C_B * (((hSeq i : ℝ) + 1) ^ (4 * s + 9) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig))))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using h1.add h2
    refine hsum.congr fun i => ?_
    dsimp only [η_raw]
    rw [show 4 * s + 12 = (4 * s + 11) + 1 by omega, show 4 * s + 9 = (4 * s + 8) + 1 by omega,
      pow_succ', pow_succ']; ring
  have hε_lim : Tendsto ε_cell atTop (𝓝 0) := by
    have h1 := (hpoly_D (4 * s + 11)).const_mul (C_L * Real.sqrt 6)
    have h2 := (effJ_rpow_neg_two_thirds_mul_poly_tendsto_zero hl hc L hSeq hsub (4 * s + 11)).const_mul (C_L * quantileWidthConst hl)
    have h3 := (hpoly_tail (4 * s + 8)).const_mul B_tot
    have hsum : Tendsto (fun i =>
        C_L * Real.sqrt 6 * (((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ)) +
        C_L * quantileWidthConst hl * (((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ))) +
        B_tot * (((hSeq i : ℝ) + 1) ^ (4 * s + 8) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig))))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (h1.add h2).add h3
    refine hsum.congr fun i => ?_
    dsimp only [ε_cell]; ring
  have hη_rate : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) ^ (1 - δ - ε) * ((hSeq i : ℝ) + 1) * η_raw i) atTop (𝓝 0) := fun ε hε => by
    have h1 : Tendsto (fun i => (2 * C_L * Real.sqrt 6) * (((hSeq i : ℝ) + 1) ^ (4 * s + 12) * (D i : ℝ) ^ (-ε))) atTop (𝓝 0) := by
      have hsub1 := sublog_exp_mul_rpow_tendsto_zero hD_top hsub le_rfl hε (4 * s + 12)
      simpa only [one_pow, mul_one, mul_zero] using hsub1.const_mul (2 * C_L * Real.sqrt 6)
    have h2 : Tendsto (fun i => (4 * C_B) * ((((hSeq i : ℝ) + 1) ^ (4 * s + 9) * (D i : ℝ) ^ (-1 : ℝ)) *
        ((D' i : ℝ) ^ (3 - δ - ε) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
      have hA := sublog_exp_mul_rpow_tendsto_zero hD_top hsub le_rfl one_pos (4 * s + 9)
      have hB := ward_rank_exponential_tail_tendsto hcRig (3 - δ - ε) hD'lim
      simpa only [one_pow, mul_one, mul_zero] using (hA.mul hB).const_mul (4 * C_B)
    have hsum : Tendsto (fun i => (2 * C_L * Real.sqrt 6) * (((hSeq i : ℝ) + 1) ^ (4 * s + 12) * (D i : ℝ) ^ (-ε)) +
        (4 * C_B) * ((((hSeq i : ℝ) + 1) ^ (4 * s + 9) * (D i : ℝ) ^ (-1 : ℝ)) *
          ((D' i : ℝ) ^ (3 - δ - ε) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [hD'eq, hD_top.eventually_ge_atTop 2] with i heq hD2
    have hD0 : (0 : ℝ) < (D i : ℝ) := by positivity
    have hp1 : (D i : ℝ) ^ (1 - δ - ε) * (D i : ℝ) ^ (-1 + δ) = (D i : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hD0]; congr 1; ring
    have hp2 : (D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (3 - δ - ε) = (D i : ℝ) ^ (1 - δ - ε) * (D i : ℝ) := by
      rw [← Real.rpow_add hD0]
      conv_rhs => arg 2; rw [← Real.rpow_one (D i : ℝ)]
      rw [← Real.rpow_add hD0]; congr 1; ring
    dsimp only [η_raw]
    rw [heq]; dsimp only [D] at hp1 hp2 ⊢
    rw [show 4 * s + 12 = (4 * s + 11) + 1 by omega, show 4 * s + 9 = (4 * s + 8) + 1 by omega]
    rw [pow_succ ((hSeq i : ℝ) + 1) (4 * s + 11), pow_succ ((hSeq i : ℝ) + 1) (4 * s + 8)]
    rw [← hp1]
    calc (2 * C_L * Real.sqrt 6) * (((hSeq i : ℝ) + 1) ^ (4 * s + 11) * ((hSeq i : ℝ) + 1) *
            (((2 ^ L.N i : ℕ) : ℝ) ^ (1 - δ - ε) * ((2 ^ L.N i : ℕ) : ℝ) ^ (-1 + δ))) +
          (4 * C_B) * ((((hSeq i : ℝ) + 1) ^ (4 * s + 8) * ((hSeq i : ℝ) + 1) * ((2 ^ L.N i : ℕ) : ℝ) ^ (-1 : ℝ)) *
            (((2 ^ L.N i : ℕ) : ℝ) ^ (3 - δ - ε) * Real.exp (-((2 ^ L.N i : ℕ) : ℝ) ^ cRig)))
        = (2 * C_L * Real.sqrt 6) * (((hSeq i : ℝ) + 1) ^ (4 * s + 11) * ((hSeq i : ℝ) + 1) *
            (((2 ^ L.N i : ℕ) : ℝ) ^ (1 - δ - ε) * ((2 ^ L.N i : ℕ) : ℝ) ^ (-1 + δ))) +
          (4 * C_B) * (((hSeq i : ℝ) + 1) ^ (4 * s + 8) * ((hSeq i : ℝ) + 1) *
            (((2 ^ L.N i : ℕ) : ℝ) ^ (-1 : ℝ) * ((2 ^ L.N i : ℕ) : ℝ) ^ (3 - δ - ε)) *
            Real.exp (-((2 ^ L.N i : ℕ) : ℝ) ^ cRig)) := by ring
      _ = (2 * C_L * Real.sqrt 6) * (((hSeq i : ℝ) + 1) ^ (4 * s + 11) * ((hSeq i : ℝ) + 1) *
            (((2 ^ L.N i : ℕ) : ℝ) ^ (1 - δ - ε) * ((2 ^ L.N i : ℕ) : ℝ) ^ (-1 + δ))) +
          (4 * C_B) * (((hSeq i : ℝ) + 1) ^ (4 * s + 8) * ((hSeq i : ℝ) + 1) *
            (((2 ^ L.N i : ℕ) : ℝ) ^ (1 - δ - ε) * ((2 ^ L.N i : ℕ) : ℝ)) *
            Real.exp (-((2 ^ L.N i : ℕ) : ℝ) ^ cRig)) := by rw [hp2]
      _ = _ := by ring
  refine ⟨ε_cell, η_raw, hε_nn, hη_nn, hε_lim, hη_lim, hη_rate, ?_⟩
  filter_upwards [hD_top.eventually_ge_atTop 2, hD'eq, hTail] with i hD2 heq htail
  have hDpos : 0 < D i := by omega
  have hN1 : 1 ≤ L.N i := by
    by_contra h0; push_neg at h0
    have hN0 : L.N i = 0 := by omega
    have : D i = 1 := by dsimp only [D]; rw [hN0]; norm_num
    omega
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
  haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
  haveI : IsProbabilityMeasure (law lam (D i)) := WallInverse.probability hl hD2
  have hPr_rare : (law lam (D i)).real (rareParam hl δ (D i)) ≤ 2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)) := by
    rw [← heq]; exact htail
  have hPr_prod : (effFactoryMeasure hl c L i).real {w | w.1 ∈ rareParam hl δ (D i)} ≤
      2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)) := by
    rw [effFactoryMeasure_eq_prod]
    have hset : {w : FactorySpace (D i) (effJ0 hl c L i) | w.1 ∈ rareParam hl δ (D i)} =
        (rareParam hl δ (D i)) ×ˢ Set.univ := by ext w; simp
    rw [hset, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    exact hPr_rare
  have hEm_prod : MeasurableSet {w : FactorySpace (D i) (effJ0 hl c L i) | w.1 ∈ rareParam hl δ (D i)} :=
    measurable_fst (measurable_rareParam hl δ (D i))
  have hae_ord : ∀ᵐ w ∂effFactoryMeasure hl c L i, order lam w.1 := ae_order_effFactoryMeasure hl c L hN1
  have hγ_ord : order lam (classicalLocation hl (D := D i)) := fun p =>
    (raw_locations hl p).1.trans (bohr_raw_radius_lt_wall hl).2.1.le
  have hslot_ord : ∀ perm : Equiv.Perm (Fin (D i)), order lam (slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) perm) :=
    fun perm p => (abs_le.mpr (newCellRep_mem hl (effJ_pos hl c L i) _)).trans (bohr_raw_radius_lt_wall hl).2.1.le
  -- Pointwise `ℓ²` distance bounds on `X ∉ rareParam`:
  have hd_Xγ : ∀ X : Fin (D i) → ℝ, X ∉ rareParam hl δ (D i) →
      Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |X p - classicalLocation hl p| ^ 2) ≤
        Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ) := fun X hX => by
    have hd2 := distance2_good_param hl hDpos hX
    have hD0 : (0 : ℝ) < (D i : ℝ) := by positivity
    refine (Real.sqrt_le_sqrt hd2).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_eq_rpow ((D i : ℝ) ^ (-2 + 2 * δ)), ← Real.rpow_mul hD0.le]
    congr 2; ring
  have hd_Xslot : ∀ (X : Fin (D i) → ℝ) (perm : Equiv.Perm (Fin (D i))), X ∉ rareParam hl δ (D i) →
      Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |X p - slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) perm p| ^ 2) ≤
        Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ) + quantileWidthConst hl * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ)) := by
    intro X perm hX
    have hD0 : (0 : ℝ) < (D i : ℝ) := by positivity
    let a : Fin (D i) → ℝ := fun p => X p - classicalLocation hl p
    let b : Fin (D i) → ℝ := fun p => classicalLocation hl p - slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) perm p
    have hab : ∀ p, |X p - slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) perm p| ≤ |a p| + |b p| := fun p => by
      dsimp only [a, b]
      calc |X p - slotRep hl _ _ perm p| = |(X p - classicalLocation hl p) + (classicalLocation hl p - slotRep hl _ _ perm p)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hA : Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |a p| ^ 2) ≤ Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ) := hd_Xγ X hX
    have hB : Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |b p| ^ 2) ≤ quantileWidthConst hl * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ)) := by
      have hsq : (D i : ℝ)⁻¹ * ∑ p : Fin (D i), |b p| ^ 2 ≤ (quantileWidthConst hl * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 := by
        calc (D i : ℝ)⁻¹ * ∑ p : Fin (D i), |b p| ^ 2
            ≤ (D i : ℝ)⁻¹ * ∑ _p : Fin (D i), (quantileWidthConst hl * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (abs_nonneg _)
                (classicalLocation_sub_slotRep_le hl hDpos (effJ0_pos hl c L i) (effJ_pos hl c L i)
                  (effJ0_dvd hl c L i) (effJ_dvd hl c L i) perm p) 2) (by positivity)
          _ = (quantileWidthConst hl * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hD0.ne']
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    -- Minkowski / Cauchy-Schwarz for `√(D⁻¹ ∑ (|a_p| + |b_p|)²) ≤ √(D⁻¹ ∑ |a_p|²) + √(D⁻¹ ∑ |b_p|²)`:
    have hcs : (∑ p : Fin (D i), |a p| * |b p|) ≤
        Real.sqrt (∑ p : Fin (D i), |a p| ^ 2) * Real.sqrt (∑ p : Fin (D i), |b p| ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin (D i) => |a p|) (fun p : Fin (D i) => |b p|)
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
      exact h2
    have hmink : Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |X p - slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) perm p| ^ 2) ≤
        Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |a p| ^ 2) + Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |b p| ^ 2) := by
      have hsq : (D i : ℝ)⁻¹ * ∑ p : Fin (D i), |X p - slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) perm p| ^ 2 ≤
          (Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |a p| ^ 2) + Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |b p| ^ 2)) ^ 2 := by
        have hstep1 : ∑ p : Fin (D i), |X p - slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) perm p| ^ 2 ≤
            ∑ p : Fin (D i), |a p| ^ 2 + 2 * ∑ p : Fin (D i), |a p| * |b p| + ∑ p : Fin (D i), |b p| ^ 2 := by
          calc ∑ p, |X p - slotRep hl _ _ perm p| ^ 2
              ≤ ∑ p, (|a p| + |b p|) ^ 2 := Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (abs_nonneg _) (hab p) 2
            _ = ∑ p, (|a p| ^ 2 + 2 * (|a p| * |b p|) + |b p| ^ 2) := Finset.sum_congr rfl fun p _ => by ring
            _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsq_rhs : (Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |a p| ^ 2) +
            Real.sqrt ((D i : ℝ)⁻¹ * ∑ p : Fin (D i), |b p| ^ 2)) ^ 2 =
            (D i : ℝ)⁻¹ * (∑ p : Fin (D i), |a p| ^ 2 +
              2 * (Real.sqrt (∑ p : Fin (D i), |a p| ^ 2) * Real.sqrt (∑ p : Fin (D i), |b p| ^ 2)) +
              ∑ p : Fin (D i), |b p| ^ 2) := by
          rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          have hsqD : Real.sqrt (D i : ℝ)⁻¹ * Real.sqrt (D i : ℝ)⁻¹ = (D i : ℝ)⁻¹ :=
            Real.mul_self_sqrt (by positivity)
          linear_combination 2 * (Real.sqrt (∑ p : Fin (D i), |a p| ^ 2) * Real.sqrt (∑ p : Fin (D i), |b p| ^ 2)) * hsqD
        rw [hsq_rhs]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    linarith
  intro ξ hξ
  -- Measurability & integrability for `k = 0, 1, 2` on `effFactoryMeasure`:
  have hclm := sampleRawFourCycleClamped_measurable hl hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
    (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i)
    s (hSeq i) A_star G_star ξ
  have hi_raw0 : Integrable (fun w => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) (effFactoryMeasure hl c L i) :=
    Integrable.of_bound (hclm.1.aestronglyMeasurable.congr (hae_ord.mono fun w hw => by
      dsimp only; unfold sampleRawFourCycleClamped; rw [clampWall_eq_self hw]))
      (C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)) (hae_ord.mono fun w hw => (hCB_raw hN1 _ _ _ _ _ _ (hSeq i) w hw hξ).1)
  have hi_raw1 : Integrable (fun w => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) (effFactoryMeasure hl c L i) :=
    Integrable.of_bound (hclm.2.1.aestronglyMeasurable.congr (hae_ord.mono fun w hw => by
      dsimp only; unfold sampleRawFourCycleDeriv1Clamped; rw [clampWall_eq_self hw]))
      (C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)) (hae_ord.mono fun w hw => (hCB_raw hN1 _ _ _ _ _ _ (hSeq i) w hw hξ).2.1)
  have hi_raw2 : Integrable (fun w => sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) (effFactoryMeasure hl c L i) :=
    Integrable.of_bound (E := HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i))
      (hclm.2.2.aestronglyMeasurable.congr (hae_ord.mono fun w hw => by
        dsimp only; unfold sampleRawFourCycleDeriv2Clamped; rw [clampWall_eq_self hw]))
      (C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)) (hae_ord.mono fun w hw => (hCB_raw hN1 _ _ _ _ _ _ (hSeq i) w hw hξ).2.2)
  have hi_cell0 : Integrable (fun w => sampleFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) (effFactoryMeasure hl c L i) :=
    Integrable.of_bound (sampleFourCycle_measurable hl _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ).aestronglyMeasurable
      (C_Bc * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)) (ae_of_all _ fun w => (hCB_cell hN1 _ _ _ _ _ _ (hSeq i) w hξ).1)
  have hi_cell1 : Integrable (fun w => sampleFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) (effFactoryMeasure hl c L i) :=
    Integrable.of_bound (sampleFourCycleDeriv1_measurable hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ).aestronglyMeasurable
      (C_Bc * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)) (ae_of_all _ fun w => (hCB_cell hN1 _ _ _ _ _ _ (hSeq i) w hξ).2.1)
  have hi_cell2 : Integrable (fun w => sampleFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) (effFactoryMeasure hl c L i) :=
    Integrable.of_bound (E := HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i))
      (sampleFourCycleDeriv2_measurable hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ).aestronglyMeasurable
      (C_Bc * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)) (ae_of_all _ fun w => (hCB_cell hN1 _ _ _ _ _ _ (hSeq i) w hξ).2.2)
  -- Helper: bound `‖∫ w, (f w - g w) ∂μ‖ ≤ ε_cell i` given good-set Lipschitz and worst-case ceiling!
  have hsplit_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f g : FactorySpace (D i) (effJ0 hl c L i) → E),
      Integrable f (effFactoryMeasure hl c L i) → Integrable g (effFactoryMeasure hl c L i) →
      (∀ w, order lam w.1 → ‖f w - g w‖ ≤ B_tot * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)) →
      (∀ w, order lam w.1 → w.1 ∉ rareParam hl δ (D i) →
        ‖f w - g w‖ ≤ C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) *
          (Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ) + quantileWidthConst hl * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ)))) →
      ‖(∫ w, f w ∂effFactoryMeasure hl c L i) - (∫ w, g w ∂effFactoryMeasure hl c L i)‖ ≤ ε_cell i := by
    intro E _ _ _ f g hfi hgi hbad hgood
    rw [← integral_sub hfi hgi]
    let Eset : Set (FactorySpace (D i) (effJ0 hl c L i)) := {w | w.1 ∈ rareParam hl δ (D i)}
    let c_good : ℝ := C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) *
      (Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ) + quantileWidthConst hl * (effJ hl c L i : ℝ) ^ (-(2 / 3 : ℝ)))
    let c_bad : ℝ := B_tot * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)
    let maj : FactorySpace (D i) (effJ0 hl c L i) → ℝ := fun w => c_good + Eset.indicator (fun _ => c_bad) w
    have hmaj_int : Integrable maj (effFactoryMeasure hl c L i) :=
      (integrable_const c_good).add ((integrable_const c_bad).indicator hEm_prod)
    have hae : ∀ᵐ w ∂effFactoryMeasure hl c L i, ‖f w - g w‖ ≤ maj w := hae_ord.mono fun w hw => by
      dsimp only [maj]
      by_cases hE : w ∈ Eset
      · rw [Set.indicator_of_mem hE]
        have : 0 ≤ c_good := by dsimp only [c_good]; positivity
        linarith [hbad w hw]
      · rw [Set.indicator_of_notMem hE, add_zero]; exact hgood w hw hE
    refine (norm_integral_le_of_norm_le hmaj_int hae).trans ?_
    dsimp only [maj]
    rw [integral_add (integrable_const c_good) ((integrable_const c_bad).indicator hEm_prod),
      integral_const, integral_indicator_const _ hEm_prod, probReal_univ, one_smul, smul_eq_mul, mul_comm]
    dsimp only [ε_cell, c_good, c_bad]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hPr_prod (by dsimp only [B_tot]; positivity))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: 0-order comparison
    have hrew : (physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i ξ +
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i) -
        physMeanMap (c := c) hl L s hSeq A_star G_star i ξ =
        (∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
          ∂effFactoryMeasure hl c L i) -
        (∫ w, sampleFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
          ∂effFactoryMeasure hl c L i) := by
      unfold physRawMeanMap physMeanMap; abel
    rw [hrew]
    refine hsplit_int _ _ hi_raw0 hi_cell0
      (fun w hw => (norm_sub_le _ _).trans (by
        have h1 := (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w hw hξ).1
        have h2 := (hCB_cell hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w hξ).1
        dsimp only [B_tot]; linarith))
      (fun w hw hnot => by
        rw [← (sampleRawFourCycle_eq_sampleFourCycle_slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i)
          (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ).1]
        have hlip := (hCL_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w.1
          (slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) w.2.2) w.2 hw (hslot_ord w.2.2) hξ).1
        exact hlip.trans (mul_le_mul_of_nonneg_left (hd_Xslot w.1 w.2.2 hnot) (by positivity)))
  · -- Part 2: 1-order comparison
    refine hsplit_int _ _ hi_raw1 hi_cell1
      (fun w hw => (norm_sub_le _ _).trans (by
        have h1 := (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w hw hξ).2.1
        have h2 := (hCB_cell hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w hξ).2.1
        dsimp only [B_tot]; linarith))
      (fun w hw hnot => by
        rw [← (sampleRawFourCycle_eq_sampleFourCycle_slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i)
          (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ).2.1]
        have hlip := (hCL_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w.1
          (slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) w.2.2) w.2 hw (hslot_ord w.2.2) hξ).2.1
        exact hlip.trans (mul_le_mul_of_nonneg_left (hd_Xslot w.1 w.2.2 hnot) (by positivity)))
  · -- Part 3: 2-order comparison
    unfold physRawMeanMapDeriv2 physMeanMapDeriv2
    refine hsplit_int (E := HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i))
      (fun w => sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      (fun w => sampleFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
      hi_raw2 hi_cell2 ?_ ?_
    · intro w hw
      have h1 := (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
        (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w hw hξ).2.2
      have h2 := (hCB_cell hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
        (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w hξ).2.2
      exact (norm_sub_le
        (sampleRawFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
        (sampleFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)).trans
        (by dsimp only [B_tot]; linarith)
    · intro w hw hnot
      dsimp only
      rw [← (sampleRawFourCycle_eq_sampleFourCycle_slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i)
        (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ).2.2]
      have hlip := (hCL_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
        (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w.1
        (slotRep hl (effJ0_pos hl c L i) (effJ_pos hl c L i) w.2.2) w.2 hw (hslot_ord w.2.2) hξ).2.2
      exact hlip.trans (mul_le_mul_of_nonneg_left (hd_Xslot w.1 w.2.2 hnot) (by positivity))
  · -- Part 4: Exact `D^{-1 + δ + o(1)}` raw sensitivity of BOTH `g_D(X, ξ) - E[g_D]` and `G_D(X, ξ) - DF_D^phys(ξ)`!
    intro X hX hXnot
    refine ⟨?_, ?_⟩
    · -- 0th-order raw sensitivity via `H_ref0 := condRawFourCycle ... γ ξ`!
      let H_ref0 : HsHead s (hSeq i) := condRawFourCycle (c := c) hl L s hSeq A_star G_star i (classicalLocation hl) ξ
      have hinner_int0 : ∀ Y : Fin (D i) → ℝ, order lam Y →
          Integrable (fun uv => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (Y, uv) ξ)
            (effInnerMeasure hl c L i) := fun Y hY => by
        have hm : Measurable (fun uv => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (Y, uv) ξ) := by
          have heq : (fun uv => sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (Y, uv) ξ) =
              (fun w => sampleRawFourCycleClamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) ∘ (fun uv => (Y, uv)) := by
            funext uv; simp only [Function.comp_apply, sampleRawFourCycleClamped, clampWall_eq_self hY]
          rw [heq]; exact hclm.1.comp (measurable_const.prodMk measurable_id)
        exact Integrable.of_bound hm.aestronglyMeasurable (C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8))
          (ae_of_all _ fun uv => (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (Y, uv) hY hξ).1)
      have hX_vs_H0 : ‖condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ - H_ref0‖ ≤
          C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ) := by
        dsimp only [H_ref0]; unfold condRawFourCycle
        rw [← integral_sub (hinner_int0 X hX) (hinner_int0 (classicalLocation hl) hγ_ord)]
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => ?_)).trans
          (by rw [probReal_univ, mul_one])
        have hlip := (hCL_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) X (classicalLocation hl) uv hX hγ_ord hξ).1
        refine hlip.trans ?_
        calc C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * Real.sqrt ((D i : ℝ)⁻¹ * ∑ p, |X p - classicalLocation hl p| ^ 2)
            ≤ C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ)) :=
              mul_le_mul_of_nonneg_left (hd_Xγ X hXnot) (by positivity)
          _ = C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ) := by ring
      have hF_vs_H0 : ‖(∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
            ∂effFactoryMeasure hl c L i) - H_ref0‖ ≤
          C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ) +
          2 * C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig))) := by
        have hmH0 : Measurable (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
            sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ) := by
          have heq : (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
              sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ) =
              (fun w => sampleRawFourCycleClamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) ∘ (fun w => (classicalLocation hl, w.2)) := by
            funext w; simp only [Function.comp_apply, sampleRawFourCycleClamped, clampWall_eq_self hγ_ord]
          rw [heq]; exact hclm.1.comp (measurable_const.prodMk measurable_snd)
        have hi_H0_prod : Integrable (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
            sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ)
            ((law lam (D i)).prod (effInnerMeasure hl c L i)) :=
          Integrable.of_bound hmH0.aestronglyMeasurable (C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8))
            (ae_of_all _ fun w => (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
              (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (classicalLocation hl, w.2) hγ_ord hξ).1)
        have hi_H0 : Integrable (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
            sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ)
            (effFactoryMeasure hl c L i) := by
          rw [effFactoryMeasure_eq_prod]; exact hi_H0_prod
        have hH_const0 : H_ref0 = ∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ
            ∂effFactoryMeasure hl c L i := by
          rw [effFactoryMeasure_eq_prod, integral_prod _ hi_H0_prod]; dsimp only; rw [integral_const, probReal_univ, one_smul]; rfl
        rw [hH_const0, ← integral_sub hi_raw0 hi_H0]
        let Eset : Set (FactorySpace (D i) (effJ0 hl c L i)) := {w | w.1 ∈ rareParam hl δ (D i)}
        let c_g : ℝ := C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ)
        let c_b : ℝ := 2 * C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)
        let maj : FactorySpace (D i) (effJ0 hl c L i) → ℝ := fun w => c_g + Eset.indicator (fun _ => c_b) w
        have hmaj_int : Integrable maj (effFactoryMeasure hl c L i) :=
          (integrable_const c_g).add ((integrable_const c_b).indicator hEm_prod)
        have hae : ∀ᵐ w ∂effFactoryMeasure hl c L i,
            ‖sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ -
              sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ‖ ≤
              maj w := hae_ord.mono fun w hw => by
          dsimp only [maj]
          by_cases hE : w ∈ Eset
          · rw [Set.indicator_of_mem hE]
            have h1 := (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
              (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w hw hξ).1
            have h2 := (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
              (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (classicalLocation hl, w.2) hγ_ord hξ).1
            have hcg : 0 ≤ c_g := by dsimp only [c_g]; positivity
            have := norm_sub_le (sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
              (sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ)
            dsimp only [c_b]; linarith
          · rw [Set.indicator_of_notMem hE, add_zero]
            have hlip := (hCL_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
              (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w.1 (classicalLocation hl) w.2 hw hγ_ord hξ).1
            refine hlip.trans ?_
            dsimp only [c_g]
            calc C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * Real.sqrt ((D i : ℝ)⁻¹ * ∑ p, |w.1 p - classicalLocation hl p| ^ 2)
                ≤ C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ)) :=
                  mul_le_mul_of_nonneg_left (hd_Xγ w.1 hE) (by positivity)
              _ = _ := by ring
        refine (norm_integral_le_of_norm_le hmaj_int hae).trans ?_
        dsimp only [maj]
        rw [integral_add (integrable_const c_g) ((integrable_const c_b).indicator hEm_prod),
          integral_const, integral_indicator_const _ hEm_prod, probReal_univ, one_smul, smul_eq_mul, mul_comm]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hPr_prod (by dsimp only [c_b]; positivity))
      have htri0 : ‖condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ -
            (∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
              ∂effFactoryMeasure hl c L i)‖ ≤
          ‖condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ - H_ref0‖ +
          ‖(∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
              ∂effFactoryMeasure hl c L i) - H_ref0‖ := by
        have h1 : condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ -
            (∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
              ∂effFactoryMeasure hl c L i) =
            (condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ - H_ref0) -
            ((∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
              ∂effFactoryMeasure hl c L i) - H_ref0) := by abel
        rw [h1]; exact norm_sub_le _ _
      dsimp only [η_raw]; linarith
    · -- 1st-order raw sensitivity via `H_ref := condRawFourCycleDeriv1 ... γ ξ`!
      let H_ref : HsOp s (hSeq i) := condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i (classicalLocation hl) ξ
      have hinner_int : ∀ Y : Fin (D i) → ℝ, order lam Y →
          Integrable (fun uv => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (Y, uv) ξ)
            (effInnerMeasure hl c L i) := fun Y hY => by
        have hm : Measurable (fun uv => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (Y, uv) ξ) := by
          have heq : (fun uv => sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (Y, uv) ξ) =
              (fun w => sampleRawFourCycleDeriv1Clamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) ∘ (fun uv => (Y, uv)) := by
            funext uv; simp only [Function.comp_apply, sampleRawFourCycleDeriv1Clamped, clampWall_eq_self hY]
          rw [heq]; exact hclm.2.1.comp (measurable_const.prodMk measurable_id)
        exact Integrable.of_bound hm.aestronglyMeasurable (C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8))
          (ae_of_all _ fun uv => (hCB_raw hN1 _ _ _ _ _ _ (hSeq i) (Y, uv) hY hξ).2.1)
      have hX_vs_H : ‖condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ - H_ref‖ ≤
          C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ) := by
        dsimp only [H_ref]; unfold condRawFourCycleDeriv1
        rw [← integral_sub (hinner_int X hX) (hinner_int (classicalLocation hl) hγ_ord)]
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv => ?_)).trans
          (by rw [probReal_univ, mul_one])
        have hlip := (hCL_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
          (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) X (classicalLocation hl) uv hX hγ_ord hξ).2.1
        refine hlip.trans ?_
        calc C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * Real.sqrt ((D i : ℝ)⁻¹ * ∑ p, |X p - classicalLocation hl p| ^ 2)
            ≤ C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ)) :=
              mul_le_mul_of_nonneg_left (hd_Xγ X hXnot) (by positivity)
          _ = C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ) := by ring
      have hF_vs_H : ‖physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ - H_ref‖ ≤
          C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ) +
          2 * C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig))) := by
        have hH_const : H_ref = ∫ w, sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ
            ∂effFactoryMeasure hl c L i := by
          have hi_H : Integrable (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
              sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ)
              ((law lam (D i)).prod (effInnerMeasure hl c L i)) := by
            have hm : Measurable (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
                sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                  (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                  (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ) := by
              have heq : (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
                  sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                    (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                    (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ) =
                  (fun w => sampleRawFourCycleDeriv1Clamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                    (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                    (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) ∘ (fun w => (classicalLocation hl, w.2)) := by
                funext w; simp only [Function.comp_apply, sampleRawFourCycleDeriv1Clamped, clampWall_eq_self hγ_ord]
              rw [heq]; exact hclm.2.1.comp (measurable_const.prodMk measurable_snd)
            exact Integrable.of_bound hm.aestronglyMeasurable (C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8))
              (ae_of_all _ fun w => (hCB_raw hN1 _ _ _ _ _ _ (hSeq i) (classicalLocation hl, w.2) hγ_ord hξ).2.1)
          rw [effFactoryMeasure_eq_prod, integral_prod _ hi_H]; dsimp only; rw [integral_const, probReal_univ, one_smul]; rfl
        have hi_H2 : Integrable (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
            sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ)
            (effFactoryMeasure hl c L i) := by
          have hm : Measurable (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
              sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ) := by
            have heq : (fun w : FactorySpace (D i) (effJ0 hl c L i) =>
                sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                  (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                  (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ) =
                (fun w => sampleRawFourCycleDeriv1Clamped hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                  (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                  (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ) ∘ (fun w => (classicalLocation hl, w.2)) := by
              funext w; simp only [Function.comp_apply, sampleRawFourCycleDeriv1Clamped, clampWall_eq_self hγ_ord]
            rw [heq]; exact hclm.2.1.comp (measurable_const.prodMk measurable_snd)
          exact Integrable.of_bound hm.aestronglyMeasurable (C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8))
            (ae_of_all _ fun w => (hCB_raw hN1 _ _ _ _ _ _ (hSeq i) (classicalLocation hl, w.2) hγ_ord hξ).2.1)
        unfold physRawMeanMapDeriv1
        rw [hH_const, ← integral_sub hi_raw1 hi_H2]
        let Eset : Set (FactorySpace (D i) (effJ0 hl c L i)) := {w | w.1 ∈ rareParam hl δ (D i)}
        let c_g : ℝ := C_L * Real.sqrt 6 * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (D i : ℝ) ^ (-1 + δ)
        let c_b : ℝ := 2 * C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)
        let maj : FactorySpace (D i) (effJ0 hl c L i) → ℝ := fun w => c_g + Eset.indicator (fun _ => c_b) w
        have hmaj_int : Integrable maj (effFactoryMeasure hl c L i) :=
          (integrable_const c_g).add ((integrable_const c_b).indicator hEm_prod)
        have hae : ∀ᵐ w ∂effFactoryMeasure hl c L i,
            ‖sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ -
              sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ‖ ≤
              maj w := hae_ord.mono fun w hw => by
          dsimp only [maj]
          by_cases hE : w ∈ Eset
          · rw [Set.indicator_of_mem hE]
            have h1 := (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
              (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w hw hξ).2.1
            have h2 := (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
              (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (classicalLocation hl, w.2) hγ_ord hξ).2.1
            have hcg : 0 ≤ c_g := by dsimp only [c_g]; positivity
            have := norm_sub_le (sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
              (sampleRawFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (classicalLocation hl, w.2) ξ)
            dsimp only [c_b]; linarith
          · rw [Set.indicator_of_notMem hE, add_zero]
            have hlip := (hCL_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
              (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) w.1 (classicalLocation hl) w.2 hw hγ_ord hξ).2.1
            refine hlip.trans ?_
            dsimp only [c_g]
            calc C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * Real.sqrt ((D i : ℝ)⁻¹ * ∑ p, |w.1 p - classicalLocation hl p| ^ 2)
                ≤ C_L * ((hSeq i : ℝ) + 1) ^ (4 * s + 11) * (Real.sqrt 6 * (D i : ℝ) ^ (-1 + δ)) :=
                  mul_le_mul_of_nonneg_left (hd_Xγ w.1 hE) (by positivity)
              _ = _ := by ring
        refine (norm_integral_le_of_norm_le hmaj_int hae).trans ?_
        dsimp only [maj]
        rw [integral_add (integrable_const c_g) ((integrable_const c_b).indicator hEm_prod),
          integral_const, integral_indicator_const _ hEm_prod, probReal_univ, one_smul, smul_eq_mul, mul_comm]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hPr_prod (by dsimp only [c_b]; positivity))
      have htri : ‖condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ -
            physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤
          ‖condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ - H_ref‖ +
          ‖physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ - H_ref‖ := by
        have h1 : condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ -
            physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ =
            (condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ - H_ref) -
            (physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ - H_ref) := by abel
        rw [h1]; exact norm_sub_le _ _
      dsimp only [η_raw]; linarith

end PhysicalRawMeanMap

/-! ### Section 4: Dependent-Family Growing-Head Whitened Operator Decorrelation -/

section DependentOperatorDecorrelation

/-- **Dependent-Family Growing-Head Whitened Operator Decorrelation:**
generalizes `whitenedAug_operator_decorrelation` to an `i`-dependent family of Banach spaces
`E : ℕ → Type*` (such as `E i := HsOp s (hSeq i)` on growing cyclic heads!) with eventual
measurability, worst-case polynomial envelope, and raw-coordinate sensitivity hypotheses. -/
theorem whitenedAug_operator_decorrelation_dep (bey : BohrBeyRigidity.BeyTheorem24) {lam δ : ℝ} (hl : 0 < lam)
    (hδ0 : 0 < δ) (hδlt : δ < 1 / 2)
    {D h : ℕ → ℕ} (hDlim : Tendsto D atTop atTop)
    (hsub : Tendsto (fun i => (h i : ℝ) / Real.log (D i : ℝ)) atTop (𝓝 0))
    {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (G : ∀ i, (Fin (D i) → ℝ) → E i) (A : ∀ i, E i) (η : ℕ → ℝ) (C_B β : ℝ)
    (hCB : 0 ≤ C_B) (hβ : 0 ≤ β)
    (hmeas : ∀ᶠ i in atTop, AEStronglyMeasurable (G i) (law lam (D i)))
    (hbound : ∀ᶠ i in atTop, ∀ X : Fin (D i) → ℝ, order lam X → ‖G i X‖ + ‖A i‖ ≤ C_B * (D i : ℝ) ^ β)
    (hsens : ∀ᶠ i in atTop, ∀ X : Fin (D i) → ℝ, order lam X → X ∉ rareParam hl δ (D i) → ‖G i X - A i‖ ≤ η i)
    (hη_nn : ∀ᶠ i in atTop, 0 ≤ η i)
    (hη_lim : Tendsto (fun i => ((h i : ℝ) + 1) * η i) atTop (𝓝 0)) :
    Tendsto (fun i => Real.sqrt (∑ a : Fin (h i + 1), ∑ b : Fin (h i + 1),
      ‖(∫ X, (whitenedAug lam (D i) (h i) X a * whitenedAug lam (D i) (h i) X b) • G i X ∂law lam (D i)) -
        (if a = b then A i else 0)‖ ^ 2)) atTop (𝓝 0) := by
  have hpd_ev := clippedModeCov_posDef_eventually bey hl hDlim hsub
  have hsup_ev := whitenedAug_sup_bound bey hl hDlim hsub (by norm_num : (0 : ℝ) < 1 / 8)
  let D' (n : ℕ) : ℕ := max 2 (D n)
  have hD'eq : ∀ᶠ n in atTop, D' n = D n :=
    (hDlim.eventually_ge_atTop 2).mono fun n hn => max_eq_right hn
  have hD'lim : Tendsto D' atTop atTop := by
    rw [tendsto_atTop_atTop] at hDlim ⊢
    intro b; obtain ⟨N, hN⟩ := hDlim b
    exact ⟨N, fun n hn => (hN n hn).trans (le_max_right _ _)⟩
  obtain ⟨cRig, hcRig, hTail⟩ := ranked_tail_param bey hl hδ0 hδlt D' (fun _ => le_max_left 2 _) hD'lim
  have hbad_lim : Tendsto (fun i =>
      2 * C_B * (((h i : ℝ) + 1) * ((D' i : ℝ) ^ (β + 3 / 2) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
    have hA := sublog_exp_mul_rpow_tendsto_zero hDlim hsub le_rfl zero_lt_one 1
    have hB := ward_rank_exponential_tail_tendsto hcRig (β + 5 / 2) hD'lim
    have hAB : Tendsto (fun i =>
        2 * C_B * (((((h i : ℝ) + 1) ^ 1) * (1 : ℝ) ^ (h i) * (D i : ℝ) ^ (-1 : ℝ)) *
          ((D' i : ℝ) ^ (β + 5 / 2) * Real.exp (-(D' i : ℝ) ^ cRig)))) atTop (𝓝 0) := by
      simpa [mul_zero] using (hA.mul hB).const_mul (2 * C_B)
    refine hAB.congr' ?_
    filter_upwards [hD'eq, hDlim.eventually_ge_atTop 2] with i heq hD2
    have hD0 : (0 : ℝ) < D i := by positivity
    rw [heq]
    have h1 : (D i : ℝ) ^ (-1 : ℝ) * (D i : ℝ) ^ (β + 5 / 2) = (D i : ℝ) ^ (β + 3 / 2) := by
      rw [← Real.rpow_add hD0]; congr 1; ring
    simp only [pow_one, one_pow, mul_one]
    linear_combination (2 * C_B * ((h i : ℝ) + 1) * Real.exp (-(D i : ℝ) ^ cRig)) * h1
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
    (by simpa [add_zero] using hη_lim.add hbad_lim)
  filter_upwards [hpd_ev, hsup_ev, hTail, hD'eq, hmeas, hbound, hsens, hη_nn] with
    i ⟨hD2, hpd⟩ hsup htail heq hmeas_i hbound_i hsens_i hη0
  haveI := WallInverse.probability hl hD2
  have hDpos : 0 < D i := by omega
  have hD0 : (0 : ℝ) < D i := by positivity
  let μ := law lam (D i)
  let Eδ := rareParam hl δ (D i)
  have hEδm : MeasurableSet Eδ := measurable_rareParam hl δ (D i)
  let Z := whitenedAug lam (D i) (h i)
  have hPr : μ.real Eδ ≤ 2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)) := by
    dsimp only [μ, Eδ]; rw [← heq]; exact htail
  have hentry : ∀ a b : Fin (h i + 1),
      ‖(∫ X, (Z X a * Z X b) • G i X ∂μ) - (if a = b then A i else 0)‖ ≤
        η i + C_B * (D i : ℝ) ^ (β + 1 / 2) * μ.real Eδ := fun a b => by
    have hZ_cont : Continuous (fun X => Z X a * Z X b) :=
      (whitenedAug_cont lam (D i) (h i) a).mul (whitenedAug_cont lam (D i) (h i) b)
    have hZ_bd : ∀ X : Fin (D i) → ℝ, |Z X a * Z X b| ≤ (D i : ℝ) ^ (1 / 2 : ℝ) := fun X => by
      have ha_le : |Z X a| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq : (Z X a) ^ 2 ≤ ∑ c : Fin (h i + 1), (Z X c) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans (by
          simpa only [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] using hsup X))
      have hb_le : |Z X b| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq : (Z X b) ^ 2 ≤ ∑ c : Fin (h i + 1), (Z X c) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans (by
          simpa only [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] using hsup X))
      rw [abs_mul]
      calc |Z X a| * |Z X b| ≤ (D i : ℝ) ^ (1 / 4 : ℝ) * (D i : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul ha_le hb_le (abs_nonneg _) (by positivity)
        _ = (D i : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hD0]; congr 1; norm_num
    have hi_G : Integrable (fun X => (Z X a * Z X b) • G i X) μ := by
      refine Integrable.of_bound (hZ_cont.aestronglyMeasurable.smul hmeas_i)
        ((D i : ℝ) ^ (1 / 2 : ℝ) * (C_B * (D i : ℝ) ^ β)) ((WallInverse.inside lam (D i)).mono fun X hX => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hZ_bd X) (by linarith [hbound_i X hX, norm_nonneg (A i)]) (norm_nonneg _) (by positivity)
    have hi_A : Integrable (fun X => (Z X a * Z X b) • A i) μ := by
      refine Integrable.of_bound (hZ_cont.aestronglyMeasurable.smul aestronglyMeasurable_const)
        ((D i : ℝ) ^ (1 / 2 : ℝ) * ‖A i‖) (ae_of_all _ fun X => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hZ_bd X) (norm_nonneg _)
    have hA_int : (∫ X, (Z X a * Z X b) • A i ∂μ) = if a = b then A i else 0 := by
      rw [integral_smul_const, whitenedAug_orthonormal hl (by norm_num : (0 : ℝ) < 1 / 8) hD2 (h i) hpd a b]
      split_ifs <;> simp
    rw [← hA_int, ← integral_sub hi_G hi_A]
    have hpt_sub : ∀ X, (Z X a * Z X b) • G i X - (Z X a * Z X b) • A i = (Z X a * Z X b) • (G i X - A i) :=
      fun X => (smul_sub _ _ _).symm
    simp_rw [hpt_sub]
    let maj (X : Fin (D i) → ℝ) : ℝ :=
      η i * |Z X a * Z X b| + Eδ.indicator (fun _ => C_B * (D i : ℝ) ^ (β + 1 / 2)) X
    have hi_Zabs : Integrable (fun X => |Z X a * Z X b|) μ := wall_int hl hD2 hZ_cont.abs
    have hmaj_int : Integrable maj μ :=
      (hi_Zabs.const_mul (η i)).add ((integrable_const _).indicator hEδm)
    have hae : ∀ᵐ X ∂μ, ‖(Z X a * Z X b) • (G i X - A i)‖ ≤ maj X :=
      (WallInverse.inside lam (D i)).mono fun X hX => by
        rw [norm_smul, Real.norm_eq_abs]; dsimp only [maj]
        by_cases hE : X ∈ Eδ
        · rw [Set.indicator_of_mem hE]
          have hGA : ‖G i X - A i‖ ≤ C_B * (D i : ℝ) ^ β := (norm_sub_le _ _).trans (hbound_i X hX)
          have h1 : |Z X a * Z X b| * ‖G i X - A i‖ ≤ C_B * (D i : ℝ) ^ (β + 1 / 2) := by
            calc |Z X a * Z X b| * ‖G i X - A i‖
                ≤ (D i : ℝ) ^ (1 / 2 : ℝ) * (C_B * (D i : ℝ) ^ β) :=
                  mul_le_mul (hZ_bd X) hGA (norm_nonneg _) (by positivity)
              _ = C_B * ((D i : ℝ) ^ β * (D i : ℝ) ^ (1 / 2 : ℝ)) := by ring
              _ = C_B * (D i : ℝ) ^ (β + 1 / 2) := by rw [← Real.rpow_add hD0]
          linarith [mul_nonneg hη0 (abs_nonneg (Z X a * Z X b))]
        · rw [Set.indicator_of_notMem hE, add_zero]
          calc |Z X a * Z X b| * ‖G i X - A i‖
              ≤ |Z X a * Z X b| * η i := mul_le_mul_of_nonneg_left (hsens_i X hX hE) (abs_nonneg _)
            _ = η i * |Z X a * Z X b| := mul_comm _ _
    refine (norm_integral_le_of_norm_le hmaj_int hae).trans ?_
    dsimp only [maj]
    rw [integral_add (hi_Zabs.const_mul (η i)) ((integrable_const _).indicator hEδm),
      integral_const_mul, integral_indicator_const _ hEδm, smul_eq_mul, mul_comm (μ.real Eδ)]
    have hE_Zabs : (∫ X, |Z X a * Z X b| ∂μ) ≤ 1 := by
      have hi_a2 : Integrable (fun X => (Z X a) ^ 2) μ := wall_int hl hD2 ((whitenedAug_cont lam (D i) (h i) a).pow 2)
      have hi_b2 : Integrable (fun X => (Z X b) ^ 2) μ := wall_int hl hD2 ((whitenedAug_cont lam (D i) (h i) b).pow 2)
      have hle : (∫ X, |Z X a * Z X b| ∂μ) ≤ ∫ X, ((Z X a) ^ 2 + (Z X b) ^ 2) / 2 ∂μ := by
        refine integral_mono hi_Zabs ((hi_a2.add hi_b2).div_const 2) fun X => ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|Z X a| - |Z X b|), sq_abs (Z X a), sq_abs (Z X b)]
      refine hle.trans_eq ?_
      rw [integral_div, integral_add hi_a2 hi_b2]
      have ha1 : (∫ X, (Z X a) ^ 2 ∂μ) = 1 := by
        simpa [sq] using whitenedAug_orthonormal hl (by norm_num : (0 : ℝ) < 1 / 8) hD2 (h i) hpd a a
      have hb1 : (∫ X, (Z X b) ^ 2 ∂μ) = 1 := by
        simpa [sq] using whitenedAug_orthonormal hl (by norm_num : (0 : ℝ) < 1 / 8) hD2 (h i) hpd b b
      rw [ha1, hb1]; norm_num
    exact add_le_add (mul_le_of_le_one_right hη0 hE_Zabs) le_rfl
  let M_e := η i + C_B * (D i : ℝ) ^ (β + 1 / 2) * μ.real Eδ
  have hMe_nn : 0 ≤ M_e := by dsimp only [M_e]; positivity
  have hsum_le : (∑ a : Fin (h i + 1), ∑ b : Fin (h i + 1),
      ‖(∫ X, (Z X a * Z X b) • G i X ∂μ) - (if a = b then A i else 0)‖ ^ 2) ≤
      (((h i : ℝ) + 1) * M_e) ^ 2 := by
    calc ∑ a : Fin (h i + 1), ∑ b : Fin (h i + 1),
          ‖(∫ X, (Z X a * Z X b) • G i X ∂μ) - (if a = b then A i else 0)‖ ^ 2
        ≤ ∑ _a : Fin (h i + 1), ∑ _b : Fin (h i + 1), M_e ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hentry a b) 2
      _ = (((h i : ℝ) + 1) * M_e) ^ 2 := by simp; ring
  refine (Real.sqrt_le_sqrt hsum_le).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  dsimp only [M_e]; rw [mul_add]
  refine add_le_add le_rfl ?_
  have hpow : (D i : ℝ) ^ (β + 1 / 2) * (D' i : ℝ) = (D' i : ℝ) ^ (β + 3 / 2) := by
    rw [heq]; conv_lhs => arg 2; rw [← Real.rpow_one (D i : ℝ)]
    rw [← Real.rpow_add hD0]; congr 1; ring
  calc ((h i : ℝ) + 1) * (C_B * (D i : ℝ) ^ (β + 1 / 2) * μ.real Eδ)
      ≤ ((h i : ℝ) + 1) * (C_B * (D i : ℝ) ^ (β + 1 / 2) * (2 * ((D' i : ℝ) * Real.exp (-(D' i : ℝ) ^ cRig)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPr (by positivity)) (by positivity)
    _ = 2 * C_B * (((h i : ℝ) + 1) * (((D i : ℝ) ^ (β + 1 / 2) * (D' i : ℝ)) * Real.exp (-(D' i : ℝ) ^ cRig))) := by ring
    _ = 2 * C_B * (((h i : ℝ) + 1) * ((D' i : ℝ) ^ (β + 3 / 2) * Real.exp (-(D' i : ℝ) ^ cRig))) := by rw [hpow]

end DependentOperatorDecorrelation

/-! ### Section 5: Master Combined Physical Response Package (`m4b3b_physical_response_package`) -/

section MasterPhysicalResponsePackage

/-- **Master M4B.3b Combined Physical Response Package (`m4b3b_physical_response_package`):**
delivers ALL FOUR physical response returns simultaneously on one common sample space, schedule,
admission event, and fixed constants `(r_phys, C_phys, I_s)` depending ONLY on `(lam, c, s)`
(preceding `L`, `hSeq`, `c_target`, and `ξSeq`):
1. Exact `C²` Bochner differentiability of `physRawMeanMap` and `physRawMeanMapDeriv1` on
   `Metric.ball 0 (chartFixedRadius A_star G_star)` and exact Fubini identity
   `DF_D^phys(ξ) = ∫ X, G_D(X, ξ) ∂law`.
2. Zero-order physical convergence `‖F_D^phys(0)‖ → 0` for any uniformly bounded target `c_target`
   (retaining `- D^{-2} • c_target i` explicitly in `physRawMeanMap`).
3. First-derivative physical convergence `‖DF_D^phys(0) - T_{h,θ}‖ → 0` and uniform inverse
   `e : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i)` with `e.toContinuousLinearMap = DF_D^phys(0)`
   and `‖e.symm.toContinuousLinearMap‖ ≤ 4 * I_s`.
4. Uniform physical Hessian `∀ᶠ i, ∀ ξ, ‖ξ‖ ≤ r_phys → ‖D²F_D^phys(ξ)‖ ≤ C_phys`.
5. Raw sensitivity `‖G_D(X, ξ) - DF_D^phys(ξ)‖ ≤ η i` on `order lam X ∧ X ∉ rareParam hl δ (2^L.N i)`
   uniformly for all `‖ξ‖ ≤ r_phys` with `((hSeq i : ℝ) + 1) * η i → 0` (at rate `D^{-1 + δ + o(1)}`),
   AND growing-head whitened operator decorrelation
   `√(∑_{a,b} ‖E[Z_a Z_b • G_D(X, ξSeq i)] - δ_{ab} DF_D^phys(ξSeq i)‖²) → 0`
   for EVERY sequence `ξSeq` with `∀ᶠ i, ‖ξSeq i‖ ≤ r_phys`! -/
theorem m4b3b_physical_response_package (bey : BohrBeyRigidity.BeyTheorem24) (published : MeckesMeckesCor17)
    {lam c δ : ℝ} (hl : 0 < lam) (hc : 0 < c) (hδ0 : 0 < δ) (hδlt : δ < 1 / 2)
    {s : ℕ} (hs : 3 ≤ s) :
    let A_star := effAStar hl (by omega : 2 ≤ s)
    let G_star := effGStar hl (by omega : 2 ≤ s)
    ∃ r_phys C_phys I_s C_B : ℝ,
      0 < r_phys ∧ 0 < C_phys ∧ 0 < I_s ∧ 0 < C_B ∧
      r_phys ≤ chartFixedRadius A_star G_star / 2 ∧
      ∀ (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ),
        Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0) →
        ∀ (c_target : ∀ i, HsHead s (hSeq i)) (M_c : ℝ),
          (∀ i, ‖c_target i‖ ≤ M_c) →
          ∃ η : ℕ → ℝ,
            (∀ i, 0 ≤ η i) ∧
            Tendsto (fun i => ((hSeq i : ℝ) + 1) * η i) atTop (𝓝 0) ∧
            (∀ ε : ℝ, 0 < ε →
              Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) ^ (1 - δ - ε) * ((hSeq i : ℝ) + 1) * η i) atTop (𝓝 0)) ∧
            -- (1) Exact C² Bochner differentiability, Fubini (0th & 1st order), fiberwise C², and fiberwise 2nd-deriv ceiling
            (∀ᶠ i in atTop, ∀ ξ ∈ Metric.ball (0 : HsHead s (hSeq i)) (chartFixedRadius A_star G_star),
              HasFDerivAt (physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i)
                (physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ) ξ ∧
              HasFDerivAt (physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i)
                (physRawMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ) ξ ∧
              physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ =
                ∫ X, condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ ∂law lam (2 ^ L.N i) ∧
              AEStronglyMeasurable (fun X => condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ)
                (law lam (2 ^ L.N i)) ∧
              physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i ξ =
                (∫ X, condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ ∂law lam (2 ^ L.N i)) -
                  (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) -
                  (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i ∧
              AEStronglyMeasurable (fun X => condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ)
                (law lam (2 ^ L.N i)) ∧
              (∀ X : Fin (2 ^ L.N i) → ℝ, order lam X →
                HasFDerivAt (condRawFourCycle (c := c) hl L s hSeq A_star G_star i X)
                  (condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ) ξ ∧
                HasFDerivAt (condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X)
                  (condRawFourCycleDeriv2 (c := c) hl L s hSeq A_star G_star i X ξ) ξ ∧
                ‖condRawFourCycleDeriv2 (c := c) hl L s hSeq A_star G_star i X ξ‖ ≤
                  C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8))) ∧
            -- (2) Zero-order physical convergence (retaining `- D^{-2} • c_target`)
            Tendsto (fun i => ‖physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i 0‖) atTop (𝓝 0) ∧
            -- (3) First-derivative convergence & uniform physical inverse `≤ 4 I_s`
            Tendsto (fun i => ‖physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 -
              cyclicTOpHs hl s (hSeq i) (effTheta hl c L i)‖) atTop (𝓝 0) ∧
            (∀ᶠ i in atTop,
              ∃ e : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i),
                e.toContinuousLinearMap = physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 ∧
                ‖e.symm.toContinuousLinearMap‖ ≤ 4 * I_s) ∧
            -- (4) Uniform physical Hessian on fixed ball `‖ξ‖ ≤ r_phys`
            (∀ᶠ i in atTop, ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_phys →
              ‖physRawMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ C_phys) ∧
            -- (5a) Uniform 0th- and 1st-order raw sensitivity at rate `D^{-1 + δ + o(1)}` on `‖ξ‖ ≤ r_phys`
            (∀ᶠ i in atTop, ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_phys →
              ∀ X : Fin (2 ^ L.N i) → ℝ, order lam X → X ∉ rareParam hl δ (2 ^ L.N i) →
                ‖condRawFourCycle (c := c) hl L s hSeq A_star G_star i X ξ -
                  (∫ w, sampleRawFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
                    (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
                    (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
                    ∂effFactoryMeasure hl c L i)‖ ≤ η i ∧
                ‖condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X ξ -
                  physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ η i) ∧
            -- (5b) Growing-head whitened operator decorrelation along ANY sequence `‖ξSeq i‖ ≤ r_phys`
            (∀ (ξSeq : ∀ i, HsHead s (hSeq i)), (∀ᶠ i in atTop, ‖ξSeq i‖ ≤ r_phys) →
              Tendsto (fun i => Real.sqrt (∑ a : Fin (hSeq i + 1), ∑ b : Fin (hSeq i + 1),
                ‖(∫ X, (whitenedAug lam (2 ^ L.N i) (hSeq i) X a * whitenedAug lam (2 ^ L.N i) (hSeq i) X b) •
                    condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X (ξSeq i) ∂law lam (2 ^ L.N i)) -
                  (if a = b then physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i (ξSeq i) else 0)‖ ^ 2))
                atTop (𝓝 0)) := by
  intro A_star G_star
  have hs2 : 2 ≤ s := by omega
  have hA_nn : 0 ≤ A_star := (effAStar_pos hl hs2).le
  have hG_nn : 0 ≤ G_star := (effGStar_pos hl hs2).le
  have hMbar_nn : 0 ≤ selectedMbar lam := le_trans zero_le_one (selectedMbar_ge_one lam)
  obtain ⟨r_cell, C_cell, hr_cell, hC_cell, hr_le_half, hcell_hess⟩ :=
    physMeanMap_uniform_hessian (c := c) hl hc hs published
  obtain ⟨c₀, I_s, θ_star, C_0, C_s, _, hIs, hθ_star, _, _, hinv_nat⟩ := cyclicTOp_uniform_hs_inverse hl s
  obtain ⟨C_B, _, hCB_pos, _, hCB_raw, _⟩ := sampleRawFourCycle_wall_bounds hl hs2 hMbar_nn hA_nn hG_nn
  let C_phys : ℝ := C_cell + 1
  refine ⟨r_cell, C_phys, I_s, C_B, hr_cell, by dsimp only [C_phys]; positivity, hIs, hCB_pos, hr_le_half, ?_⟩
  intro L hSeq hsub c_target M_c hc_bd
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hN1_ev : ∀ᶠ i in atTop, 1 ≤ L.N i :=
    (hD_top.eventually_ge_atTop 2).mono fun i hD2 => by
      by_contra h0; push_neg at h0
      have hN0 : L.N i = 0 := by omega
      have : D i = 1 := by dsimp only [D]; rw [hN0]; norm_num
      omega
  obtain ⟨ε_cell, η, hε_nn, hη_nn, hε_lim, hη_lim, hη_rate, hcomp_ev⟩ :=
    physRawMeanMap_cell_comparison_and_sensitivity bey hl hc hδ0 hδlt L hs2 hSeq hsub hA_nn hG_nn c_target
  obtain ⟨_, _, hcell_zero, hcell_deriv, _⟩ :=
    cellDerivZero_uniform_hs_inverse (c := c) hl hc published L hs2 hSeq hsub
  have hr_le_R : r_cell ≤ chartFixedRadius A_star G_star :=
    hr_le_half.trans (by linarith [chartFixedRadius_pos A_star G_star])
  have h0_le_R : (0 : ℝ) ≤ chartFixedRadius A_star G_star := (chartFixedRadius_pos A_star G_star).le
  -- (2) Zero-order physical convergence (retaining `- D^{-2} • c_target`)
  have hphys_zero : Tendsto (fun i => ‖physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i 0‖) atTop (𝓝 0) := by
    have hct_lim : Tendsto (fun i => ((D i : ℝ)⁻¹ ^ 2) * max M_c 0) atTop (𝓝 0) := by
      have hinv := (tendsto_inv_atTop_zero.comp hDr_top).pow 2
      simpa only [zero_pow two_ne_zero, zero_mul] using hinv.mul_const (max M_c 0)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [add_zero] using (hε_lim.add hcell_zero).add hct_lim)
    filter_upwards [hcomp_ev] with i hcomp
    have h0 := (hcomp 0 (by simpa using h0_le_R)).1
    have hsplit : physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i 0 =
        ((physRawMeanMap (c := c) hl L s hSeq A_star G_star c_target i 0 +
            (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i) -
          physMeanMap (c := c) hl L s hSeq A_star G_star i 0) +
        physMeanMap (c := c) hl L s hSeq A_star G_star i 0 -
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i := by abel
    rw [hsplit]
    have hct : ‖(((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i‖ ≤ ((D i : ℝ)⁻¹ ^ 2) * max M_c 0 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((hc_bd i).trans (le_max_left _ _)) (sq_nonneg _)
    calc ‖_‖ ≤ ‖_ + _‖ + ‖(((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i‖ := norm_sub_le _ _
      _ ≤ (‖_‖ + ‖physMeanMap (c := c) hl L s hSeq A_star G_star i 0‖) + _ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ε_cell i + ‖physMeanMap (c := c) hl L s hSeq (effAStar hl hs2) (effGStar hl hs2) i 0‖ + ((D i : ℝ)⁻¹ ^ 2) * max M_c 0 := by
          dsimp only [A_star, G_star] at h0 ⊢
          exact add_le_add (add_le_add h0 le_rfl) hct
  -- (3a) First-derivative physical convergence `‖DF_D^phys(0) - T_{h,θ}‖ → 0`
  have hphys_deriv : Tendsto (fun i => ‖physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 -
      cyclicTOpHs hl s (hSeq i) (effTheta hl c L i)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa [add_zero] using hε_lim.add hcell_deriv)
    filter_upwards [hcomp_ev] with i hcomp
    have h1 := (hcomp 0 (by simpa using h0_le_R)).2.1
    have hsplit : physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 -
        cyclicTOpHs hl s (hSeq i) (effTheta hl c L i) =
        (physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 -
          physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0) +
        (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 -
          cyclicTOpHs hl s (hSeq i) (effTheta hl c L i)) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  -- (3b) Eventual uniform physical inverse `‖DF_D^phys(0)⁻¹‖ ≤ 4 I_s` via `continuousLinearEquiv_of_pert`!
  have hphys_inv : ∀ᶠ i in atTop,
      ∃ e : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i),
        e.toContinuousLinearMap = physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 ∧
        ‖e.symm.toContinuousLinearMap‖ ≤ 4 * I_s := by
    filter_upwards [eff_eq_selected_eventually hl hc L,
      (eff_theta_tendsto_zero hl hc L).eventually (Iic_mem_nhds hθ_star),
      hphys_deriv.eventually (Iic_mem_nhds (show (0 : ℝ) < (2 * (2 * I_s))⁻¹ by positivity))] with i heff hθ_le hpert
    have hθ0 : 0 ≤ effTheta hl c L i := by
      rw [heff.2.2.2.1]; exact (slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _).le
    obtain ⟨e_nat, he_eq, he_inv⟩ := (hinv_nat (hSeq i) (effTheta hl c L i) hθ0 hθ_le).2.2.2
    let e_lin : HsHead s (hSeq i) ≃ₗ[ℝ] HsHead s (hSeq i) :=
      (HsHead.toSubEquiv s (hSeq i)).trans (e_nat.trans (HsHead.toSubEquiv s (hSeq i)).symm)
    let e₀ : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i) :=
      { toLinearEquiv := e_lin
        continuous_toFun := e_lin.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := e_lin.symm.toLinearMap.continuous_of_finiteDimensional }
    have he0_eq : e₀.toContinuousLinearMap = cyclicTOpHs hl s (hSeq i) (effTheta hl c L i) := by
      apply ContinuousLinearMap.ext; intro v
      change (HsHead.toSubEquiv s (hSeq i)).symm (e_nat v.toSub) =
        (HsHead.toSubEquiv s (hSeq i)).symm (cyclicTOpRestrict hl (hSeq i) (effTheta hl c L i) v.toSub)
      rw [he_eq]
    have he0_inv : ‖e₀.symm.toContinuousLinearMap‖ ≤ 2 * I_s := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change hsNorm s (e_nat.symm v.toSub).val ≤ 2 * I_s * hsNorm s v.toSub.val
      exact he_inv v.toSub
    have hpert' : ‖physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 - e₀.toContinuousLinearMap‖ ≤
        (2 * (2 * I_s))⁻¹ := by rwa [he0_eq]
    obtain ⟨e, he1, he2⟩ := continuousLinearEquiv_of_pert e₀ (by positivity : 0 < 2 * I_s) he0_inv hpert'
    exact ⟨e, he1, he2.trans_eq (by ring)⟩
  -- (4) Uniform physical Hessian on fixed ball `‖ξ‖ ≤ r_cell`!
  have hphys_hess : ∀ᶠ i in atTop, ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_cell →
      ‖physRawMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ‖ ≤ C_phys := by
    filter_upwards [hcell_hess L hSeq hsub, hcomp_ev,
      hε_lim.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hch hcomp hε1
    intro ξ hξ
    have h1 := hch ξ hξ
    have h2 := (hcomp ξ (hξ.trans hr_le_R)).2.2.1
    have htri := norm_le_insert' (physRawMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ)
      (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ)
    dsimp only [C_phys]; linarith
  refine ⟨η, hη_nn, hη_lim, hη_rate, ?_, hphys_zero, hphys_deriv, hphys_inv, hphys_hess, ?_, ?_⟩
  · -- (1) Exact C² Bochner differentiability, Fubini (0th & 1st order), fiberwise C², and fiberwise 2nd-deriv ceiling
    filter_upwards [hN1_ev] with i hN1
    haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
    intro ξ hξ
    have hξR : ‖ξ‖ ≤ chartFixedRadius A_star G_star := by
      have h1 := Metric.mem_ball.mp hξ; rw [dist_zero_right] at h1; exact h1.le
    have h := physRawMeanMap_c2_and_fubini (c := c) hl L hs2 hSeq hA_nn hG_nn c_target hN1 hξ
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun X hX => ?_⟩
    refine ⟨(h.2.2.2.2.2.2 X hX).1, (h.2.2.2.2.2.2 X hX).2, ?_⟩
    unfold condRawFourCycleDeriv2
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv =>
      (hCB_raw hN1 (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryHaarTol L.N i)
        (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) (hSeq i) (X, uv) hX hξR).2.2)).trans
      (by rw [probReal_univ, mul_one])
  · -- (5a) Uniform 0th- and 1st-order raw sensitivity on `‖ξ‖ ≤ r_cell`
    filter_upwards [hcomp_ev] with i hcomp
    intro ξ hξ X hX hXnot
    exact (hcomp ξ (hξ.trans hr_le_R)).2.2.2 X hX hXnot
  · -- (5b) Growing-head whitened operator decorrelation along ANY sequence `∀ᶠ i, ‖ξSeq i‖ ≤ r_cell`!
    intro ξSeq hξSeq
    refine whitenedAug_operator_decorrelation_dep bey hl hδ0 hδlt hD_top hsub
      (E := fun i => HsOp s (hSeq i))
      (G := fun i X => condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X (ξSeq i))
      (A := fun i => physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i (ξSeq i))
      (η := η) (C_B := 2 * C_B) (β := 1) (by positivity) zero_le_one ?_ ?_ ?_ (Eventually.of_forall hη_nn) hη_lim
    · -- Eventually `AEStronglyMeasurable`
      filter_upwards [hN1_ev, hξSeq] with i hN1 hξ_le
      have hξ_ball : ξSeq i ∈ Metric.ball (0 : HsHead s (hSeq i)) (chartFixedRadius A_star G_star) := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [hr_le_half, chartFixedRadius_pos A_star G_star]
      exact (physRawMeanMap_c2_and_fubini (c := c) hl L hs2 hSeq hA_nn hG_nn c_target hN1 hξ_ball).2.2.2.1
    · -- Eventually polynomial envelope `‖G i X‖ + ‖A i‖ ≤ 2 * C_B * D^1` on `order lam X`!
      have hpoly_le_D : ∀ᶠ i in atTop, ((hSeq i : ℝ) + 1) ^ (4 * s + 8) ≤ (D i : ℝ) := by
        have hlim := sublog_exp_mul_rpow_tendsto_zero hD_top hsub le_rfl one_pos (4 * s + 8)
        filter_upwards [hlim.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
          hD_top.eventually_ge_atTop 2] with i hle hD2
        have hD0 : (0 : ℝ) < (D i : ℝ) := by positivity
        simp only [one_pow, mul_one, Real.rpow_neg_one] at hle
        calc ((hSeq i : ℝ) + 1) ^ (4 * s + 8)
            = (((hSeq i : ℝ) + 1) ^ (4 * s + 8) * (D i : ℝ)⁻¹) * (D i : ℝ) := by field_simp [hD0.ne']
          _ ≤ 1 * (D i : ℝ) := mul_le_mul_of_nonneg_right hle hD0.le
          _ = (D i : ℝ) := one_mul _
      filter_upwards [hN1_ev, hξSeq, hpoly_le_D] with i hN1 hξ_le hpow_le
      haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
      haveI : IsProbabilityMeasure (effInnerMeasure hl c L i) := effInnerMeasure_isProbability hl c L i
      intro X hX
      have hξR : ‖ξSeq i‖ ≤ chartFixedRadius A_star G_star := hξ_le.trans hr_le_R
      have hG_bd : ‖condRawFourCycleDeriv1 (c := c) hl L s hSeq A_star G_star i X (ξSeq i)‖ ≤
          C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) := by
        unfold condRawFourCycleDeriv1
        exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun uv =>
          (hCB_raw hN1 _ _ _ _ _ _ (hSeq i) (X, uv) hX hξR).2.1)).trans (by rw [probReal_univ, mul_one])
      have hA_bd : ‖physRawMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i (ξSeq i)‖ ≤
          C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) := by
        unfold physRawMeanMapDeriv1
        exact (norm_integral_le_of_norm_le_const ((ae_order_effFactoryMeasure hl c L hN1).mono fun w hw =>
          (hCB_raw hN1 _ _ _ _ _ _ (hSeq i) w hw hξR).2.1)).trans (by rw [probReal_univ, mul_one])
      rw [Real.rpow_one]
      have h1 : 2 * C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8) ≤ 2 * C_B * (D i : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
    · -- Eventually raw sensitivity
      filter_upwards [hcomp_ev, hξSeq] with i hcomp hξ_le
      intro X hX hXnot
      exact ((hcomp (ξSeq i) (hξ_le.trans hr_le_R)).2.2.2 X hX hXnot).2

end MasterPhysicalResponsePackage

end SixBirdsBH.Replica.Gravitational.WallChart
