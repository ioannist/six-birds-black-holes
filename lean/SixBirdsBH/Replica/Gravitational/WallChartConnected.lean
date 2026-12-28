import SixBirdsBH.Replica.Gravitational.WallChartResponseHessAlg2
import SixBirdsBH.Replica.Gravitational.WallChartTransfer

/-!
# M4B.3b File 2: Value-Level Opposite-Cut Cancellation and Uniform Connected-Jet Contraction (`WallChartConnected`)

Implements the real second-jet (`Jet2`) algebra, value-level opposite-cut cancellation,
and uniform connected mixed-`H^s` contraction for the flat-`κ₂` geodesic four-cycle response
`modelFourCycleFlat`:

1. **Section 1 (`RealJet2`):** Taylor-normalized real second jets `Jet2 α := {c0, c1, c2}`,
   truncated-convolution multiplication, `Jet2.invSqrt`, `HasJet2At` calculus rules,
   uniqueness, constant-difference invariance `HasJet2At.c1_c2_eq_of_sub_const`, and
   real polarization (`norm_fderiv2_le_of_diag_jet2`) returning to `fderiv ℝ (fderiv ℝ F) ξ`.
2. **Section 2 (`HsKJet2Algebra`):** `Jet2`-valued `IsHsK s` algebra wrapping
   `WallChartResponseHessAlg2` (`hsKMul`, `hsKInvSqrt`, `hsKPullback`, `hsKFreeze`,
   `liftOp1`, `liftOp2`), plus mode-`0` internal contractions `contractOpN0` and `contractOpM0`
   with zero head-size dependence.
3. **Section 3 (`OppositeCutCancel`):** value-level flat-`κ₂` symbols `flatA`, `flatGammaSymm`,
   `symAlpha`, `symBeta`, `modelFourCycleFlat`, and `modelFourCycleFlatDistinct`;
   undifferentiated exact opposite-cut cancellation `modelFourCycleFlat_sub_distinct_const`
   (using `krewerasCutZero_factor`, `rotCactus`, `kreweras_opp_both_implies_adj`, and
   `kreweras_same_iff_no_straddle`), yielding exact equality of first and second jets on
   `DistinctCorners` without expanding differentiated graphs.
4. **Section 4 (`ConnectedJetContraction`):** Kreweras-collapsed `supSliceL1`/`weightedL1`
   comparison for `cumulantProdFlat` at all degrees `1 ≤ k ≤ 12` (zero `J₀` loss via
   `supSliceL1_treeProd_le`), smooth `HsKJet2` decomposition `S_nat + ΔS` of the edge symbols
   on `wtPM_pos`, diagonal mask removal at `O((h+1)^C J⁻¹)`, and one generic `K`-block
   contraction (`opN` on the native main term, `opM` + `weightedL1` on slow discrepancies)
   delivering `modelFourCycleFlatPM_uniform_hessian`.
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

private lemma hsK_zero (s k : ℕ) : IsHsK s (0 : (Fin k → ℕ) → ℂ) := (hsKNorm_zero s k).1

private lemma hsKNorm_fun_zero (s k : ℕ) :
    hsKNorm s (fun _ : Fin k → ℕ => (0 : ℂ)) = 0 := (hsKNorm_zero s k).2

private lemma hsKEval_zero {lam : ℝ} {k : ℕ} (zs : Fin k → ℝ) :
    hsKEval lam (0 : (Fin k → ℕ) → ℂ) zs = 0 := by
  simp [hsKEval]

private lemma hsKEval_fun_zero {lam : ℝ} {k : ℕ} (zs : Fin k → ℝ) :
    hsKEval lam (fun _ : Fin k → ℕ => (0 : ℂ)) zs = 0 := by
  simp [hsKEval]

private theorem wtPM_pos_pos {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (u : Fin J₀ × Fin J) :
    0 < wtPM_pos hl hJ₀ hJ τ b u := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : NoAtoms μ := qLaw_noAtoms hl
  have hr0 : ∀ k : ℕ, 0 ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * b)) := fun _ => (Real.exp_pos _).le
  have hr1 : ∀ k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) * b)) < 1 := fun _ =>
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hb))
  have hJ₀_le1 : (J₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hJ₀)
  have hf_nn : ∀ k : ℕ, 0 ≤ poissonWeight τ (k + 1) *
      ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
        mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ := fun k =>
    mul_nonneg (poissonWeight_nonneg hτ.le _) (setIntegral_nonneg measurableSet_Ioc fun x hx =>
      setIntegral_nonneg measurableSet_Ioc fun y hy =>
        (mehlerKernel_pos_Icc hl (hr0 k) (hr1 k) (coarseCellSet_subset_Icc hl hJ₀ u.1 hx)
          (coarseCellSet_subset_Icc hl hJ u.2 hy)).le)
  have hsum : Summable (fun k : ℕ => poissonWeight τ (k + 1) *
      ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
        mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ) := by
    refine ((poissonWeight_summable τ).comp_injective Nat.succ_injective).of_nonneg_of_le hf_nn fun k =>
      mul_le_of_le_one_right (poissonWeight_nonneg hτ.le _) ?_
    have hcont := mehlerKernel_continuousOn hl (hr0 k) (hr1 k)
    have hco := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 k) (hr1 k) measurableSet_Ioc
      (coarseCellSet_subset_Icc hl hJ u.2) (g := fun _ => (1 : ℝ)) continuousOn_const
    simp only [mul_one] at hco
    calc _ ≤ ∫ x in coarseCellSet hl hJ₀ u.1, (1 : ℝ) ∂μ := by
          refine setIntegral_mono_on ((hco.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ u.1))
            (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
          have h1 : (∫ y, mehlerKernel lam (Real.exp (-(((k + 1 : ℕ) : ℝ) * b))) x y ∂μ) = 1 := by
            simpa [orthoQHermite_zero] using orthoQHermite_mehler_eigen hl (hr0 k) (hr1 k) 0 (coarseCellSet_subset_Icc hl hJ₀ u.1 hx)
          rw [← h1]
          exact setIntegral_le_integral
            (qLaw_integrable_of_continuousOn hl (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
              ⟨coarseCellSet_subset_Icc hl hJ₀ u.1 hx, hy⟩))
            ((qLaw_ae_mem_Icc hl).mono fun y hy => (mehlerKernel_pos_Icc hl (hr0 k) (hr1 k) (coarseCellSet_subset_Icc hl hJ₀ u.1 hx) hy).le)
      _ = (J₀ : ℝ)⁻¹ := by
          have h1 : (∫ x in coarseCellSet hl hJ₀ u.1, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hJ₀ u.1 x ∂μ := by
            unfold coarseCellInd coarseCellSet; exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm
          rw [h1]; exact integral_coarseCellInd hl hJ₀ u.1
      _ ≤ 1 := hJ₀_le1
  have hle : poissonWeight τ 1 *
      ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
        mehlerKernel lam (Real.exp (-(((0 + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ ≤ wtPM_pos hl hJ₀ hJ τ b u :=
    hsum.le_tsum 0 (fun k _ => hf_nn k)
  refine lt_of_lt_of_le ?_ hle
  have hpw : 0 < poissonWeight τ 1 := by
    unfold poissonWeight; positivity
  refine mul_pos hpw ?_
  have hcont0 := mehlerKernel_continuousOn hl (hr0 0) (hr1 0)
  have hcomp : IsCompact (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)).Nonempty := by
    have ha := (bohr_raw_radius_lt_wall hl).1
    exact ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont0
  set c₀ : ℝ := mehlerKernel lam (Real.exp (-(((0 + 1 : ℕ) : ℝ) * b))) x₀ y₀
  have hc₀_pos : 0 < c₀ := mehlerKernel_pos_Icc hl (hr0 0) (hr1 0) hx₀ hy₀
  have hco0 := mehlerKernel_mul_setIntegral_continuousOn hl (hr0 0) (hr1 0) measurableSet_Ioc
    (coarseCellSet_subset_Icc hl hJ u.2) (g := fun _ => (1 : ℝ)) continuousOn_const
  simp only [mul_one] at hco0
  have hint_const : ∀ {K : ℕ} (hK : 0 < K) (α : Fin K) (c : ℝ),
      (∫ x in coarseCellSet hl hK α, c ∂μ) = c * (K : ℝ)⁻¹ := fun {K} hK α c => by
    have h1 : (∫ x in coarseCellSet hl hK α, (1 : ℝ) ∂μ) = (K : ℝ)⁻¹ := by
      have h2 : (∫ x in coarseCellSet hl hK α, (1 : ℝ) ∂μ) = ∫ x, coarseCellInd hl hK α x ∂μ := by
        unfold coarseCellInd coarseCellSet; exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm
      rw [h2]; exact integral_coarseCellInd hl hK α
    calc (∫ x in coarseCellSet hl hK α, c ∂μ)
        = ∫ x in coarseCellSet hl hK α, c * (1 : ℝ) ∂μ := by simp
      _ = c * ∫ x in coarseCellSet hl hK α, (1 : ℝ) ∂μ := MeasureTheory.integral_const_mul c _
      _ = c * (K : ℝ)⁻¹ := by rw [h1]
  have hlow : c₀ * (J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ ≤
      ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
        mehlerKernel lam (Real.exp (-(((0 + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ := by
    calc c₀ * (J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹
        = ∫ x in coarseCellSet hl hJ₀ u.1, (c₀ * (J : ℝ)⁻¹) ∂μ := (hint_const hJ₀ u.1 _).symm
      _ ≤ ∫ x in coarseCellSet hl hJ₀ u.1, ∫ y in coarseCellSet hl hJ u.2,
            mehlerKernel lam (Real.exp (-(((0 + 1 : ℕ) : ℝ) * b))) x y ∂μ ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            ((hco0.integrableOn_compact isCompact_Icc).mono_set (coarseCellSet_subset_Icc hl hJ₀ u.1))
            measurableSet_Ioc fun x hx => ?_
          rw [← hint_const hJ u.2 c₀]
          refine setIntegral_mono_on (integrableOn_const (by simp))
            ((hcont0.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
              ⟨coarseCellSet_subset_Icc hl hJ₀ u.1 hx, hy⟩).integrableOn_compact isCompact_Icc |>.mono_set
                (coarseCellSet_subset_Icc hl hJ u.2))
            measurableSet_Ioc fun y hy =>
              hmin (show (x, y) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
                  Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) from
                ⟨coarseCellSet_subset_Icc hl hJ₀ u.1 hx, coarseCellSet_subset_Icc hl hJ u.2 hy⟩)
  have hpos_low : 0 < c₀ * (J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ := by
    have : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
    have : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
    positivity
  exact lt_of_lt_of_le hpos_low hlow

/-! ### Section 1: Real Second Jets (`Jet2`), Calculus Rules, and Polarization Return -/

section RealJet2

/-- Taylor-normalized real second jet representing `f(t) = c0 + c1 * t + c2 * t² + o(t²)`,
i.e. `c0 = f(0)`, `c1 = f'(0)`, `c2 = f''(0) / 2`. -/
@[ext]
structure Jet2 (α : Type*) where
  c0 : α
  c1 : α
  c2 : α

namespace Jet2

def map {α β : Type*} (φ : α → β) (j : Jet2 α) : Jet2 β :=
  ⟨φ j.c0, φ j.c1, φ j.c2⟩

def const {α : Type*} [Zero α] (a : α) : Jet2 α :=
  ⟨a, 0, 0⟩

def linear {α : Type*} [Zero α] (a b : α) : Jet2 α :=
  ⟨a, b, 0⟩

def add {α : Type*} [Add α] (x y : Jet2 α) : Jet2 α :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

def sub {α : Type*} [Sub α] (x y : Jet2 α) : Jet2 α :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩

def neg {α : Type*} [Neg α] (x : Jet2 α) : Jet2 α :=
  ⟨-x.c0, -x.c1, -x.c2⟩

def smul {R α : Type*} [SMul R α] (r : R) (x : Jet2 α) : Jet2 α :=
  ⟨r • x.c0, r • x.c1, r • x.c2⟩

/-- Truncated convolution `(a0, a1, a2) * (b0, b1, b2) = (a0 b0, a1 b0 + a0 b1, a2 b0 + a1 b1 + a0 b2)`. -/
def mul {α : Type*} [Mul α] [Add α] (x y : Jet2 α) : Jet2 α :=
  ⟨x.c0 * y.c0, x.c1 * y.c0 + x.c0 * y.c1, x.c2 * y.c0 + x.c1 * y.c1 + x.c0 * y.c2⟩

def ofReal (x : Jet2 ℝ) : Jet2 ℂ :=
  x.map (fun r : ℝ => (r : ℂ))

def re (x : Jet2 ℂ) : Jet2 ℝ :=
  x.map Complex.re

def conjJet (x : Jet2 ℂ) : Jet2 ℂ :=
  x.map star

/-- Exact second jet of `t ↦ (1 + C(t))^{-1/2}` from the Taylor jet `C = (c0, c1, c2)`. -/
def invSqrt (C : Jet2 ℝ) : Jet2 ℝ :=
  let g0 : ℝ := (Real.sqrt (1 + C.c0))⁻¹
  ⟨g0, -(1 / 2 : ℝ) * g0 ^ 3 * C.c1, (3 / 8 : ℝ) * g0 ^ 5 * C.c1 ^ 2 - (1 / 2 : ℝ) * g0 ^ 3 * C.c2⟩

/-- Sum norm `‖j.c0‖ + ‖j.c1‖ + ‖j.c2‖` on a normed space. -/
def sumNorm {E : Type*} [Norm E] (j : Jet2 E) : ℝ :=
  ‖j.c0‖ + ‖j.c1‖ + ‖j.c2‖

theorem sumNorm_nonneg {E : Type*} [NormedAddCommGroup E] (j : Jet2 E) : 0 ≤ j.sumNorm := by
  unfold sumNorm; positivity

theorem sumNorm_mul_le {A : Type*} [NormedRing A] (x y : Jet2 A) :
    (x.mul y).sumNorm ≤ x.sumNorm * y.sumNorm := by
  unfold sumNorm mul
  have h0 : ‖x.c0 * y.c0‖ ≤ ‖x.c0‖ * ‖y.c0‖ := norm_mul_le _ _
  have h1 : ‖x.c1 * y.c0 + x.c0 * y.c1‖ ≤ ‖x.c1‖ * ‖y.c0‖ + ‖x.c0‖ * ‖y.c1‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have h2 : ‖x.c2 * y.c0 + x.c1 * y.c1 + x.c0 * y.c2‖ ≤
      ‖x.c2‖ * ‖y.c0‖ + ‖x.c1‖ * ‖y.c1‖ + ‖x.c0‖ * ‖y.c2‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
      (norm_mul_le _ _))
  have hnn : 0 ≤ ‖x.c1‖ * ‖y.c2‖ + ‖x.c2‖ * ‖y.c1‖ + ‖x.c2‖ * ‖y.c2‖ := by positivity
  linarith

end Jet2

/-- A curve `f : ℝ → E` has Taylor second jet `j` at `0`:
`f 0 = j.c0`, and there is a local derivative `f'` near `0` with `f' 0 = j.c1` and `HasDerivAt f' (2 • j.c2) 0`. -/
def HasJet2At {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (j : Jet2 E) : Prop :=
  f 0 = j.c0 ∧ ∃ f' : ℝ → E, (∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) ∧ f' 0 = j.c1 ∧ HasDerivAt f' ((2 : ℝ) • j.c2) 0

theorem HasJet2At.unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {j₁ j₂ : Jet2 E} (h₁ : HasJet2At f j₁) (h₂ : HasJet2At f j₂) : j₁ = j₂ := by
  rcases h₁ with ⟨h10, f₁', hf₁, hf₁0, hd₁⟩
  rcases h₂ with ⟨h20, f₂', hf₂, hf₂0, hd₂⟩
  have heq_f' : f₁' =ᶠ[𝓝 0] f₂' := by
    filter_upwards [hf₁, hf₂] with t ht₁ ht₂
    exact ht₁.unique ht₂
  have hd₂' : HasDerivAt f₁' ((2 : ℝ) • j₂.c2) 0 := hd₂.congr_of_eventuallyEq heq_f'
  have hc2 : (2 : ℝ) • j₁.c2 = (2 : ℝ) • j₂.c2 := hd₁.unique hd₂'
  have hc2' : j₁.c2 = j₂.c2 := smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) hc2
  ext
  · exact h10.symm.trans h20
  · exact hf₁0.symm.trans ((Filter.EventuallyEq.eq_of_nhds heq_f').trans hf₂0)
  · exact hc2'

theorem HasJet2At.congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {j : Jet2 E} (hf : HasJet2At f j) (hfg : g =ᶠ[𝓝 0] f) : HasJet2At g j := by
  rcases hf with ⟨h0, f', hd, h1, h2⟩
  refine ⟨(Filter.EventuallyEq.eq_of_nhds hfg).trans h0, f', ?_, h1, h2⟩
  filter_upwards [hfg.eventuallyEq_nhds, hd] with t ht hdt
  exact hdt.congr_of_eventuallyEq ht

theorem HasJet2At.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    HasJet2At (fun _ : ℝ => c) (Jet2.const c) :=
  ⟨rfl, fun _ => 0, Eventually.of_forall fun t => hasDerivAt_const t c, rfl, by simpa [Jet2.const] using hasDerivAt_const (0 : ℝ) (0 : E)⟩

theorem HasJet2At.linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasJet2At (fun t : ℝ => a + t • b) (Jet2.linear a b) := by
  refine ⟨by simp [Jet2.linear], fun _ => b, Eventually.of_forall fun t => ?_, rfl,
    by simpa [Jet2.linear] using hasDerivAt_const (0 : ℝ) b⟩
  exact ((hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const b)).congr_deriv (by simp)

theorem HasJet2At.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {jf jg : Jet2 E} (hf : HasJet2At f jf) (hg : HasJet2At g jg) :
    HasJet2At (fun t => f t + g t) (jf.add jg) := by
  rcases hf with ⟨h10, f', hf', h11, h12⟩
  rcases hg with ⟨h20, g', hg', h21, h22⟩
  refine ⟨by simp [Jet2.add, h10, h20], fun t => f' t + g' t, ?_, by simp [Jet2.add, h11, h21],
    by simpa [Jet2.add, smul_add] using h12.add h22⟩
  filter_upwards [hf', hg'] with t ht1 ht2
  exact ht1.add ht2

theorem HasJet2At.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {jf jg : Jet2 E} (hf : HasJet2At f jf) (hg : HasJet2At g jg) :
    HasJet2At (fun t => f t - g t) (jf.sub jg) := by
  rcases hf with ⟨h10, f', hf', h11, h12⟩
  rcases hg with ⟨h20, g', hg', h21, h22⟩
  refine ⟨by simp [Jet2.sub, h10, h20], fun t => f' t - g' t, ?_, by simp [Jet2.sub, h11, h21],
    by simpa [Jet2.sub, smul_sub] using h12.sub h22⟩
  filter_upwards [hf', hg'] with t ht1 ht2
  exact ht1.sub ht2

theorem HasJet2At.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {jf : Jet2 E} (hf : HasJet2At f jf) :
    HasJet2At (fun t => -f t) jf.neg := by
  rcases hf with ⟨h0, f', hf', h1, h2⟩
  refine ⟨by simp [Jet2.neg, h0], fun t => -f' t, ?_, by simp [Jet2.neg, h1],
    by simpa [Jet2.neg, smul_neg] using h2.neg⟩
  filter_upwards [hf'] with t ht
  exact ht.neg

theorem HasJet2At.smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) {f : ℝ → E} {jf : Jet2 E} (hf : HasJet2At f jf) :
    HasJet2At (fun t => r • f t) (jf.smul r) := by
  rcases hf with ⟨h0, f', hf', h1, h2⟩
  refine ⟨by simp [Jet2.smul, h0], fun t => r • f' t, ?_, by simp [Jet2.smul, h1], ?_⟩
  · filter_upwards [hf'] with t ht; exact ht.const_smul r
  · rw [Jet2.smul]; exact (h2.const_smul r).congr_deriv (smul_comm r (2 : ℝ) jf.c2)

theorem HasJet2At.const_mul_complex (c : ℂ) {f : ℝ → ℂ} {jf : Jet2 ℂ} (hf : HasJet2At f jf) :
    HasJet2At (fun t => c * f t) (jf.map (c * ·)) := by
  rcases hf with ⟨h0, f', hf', h1, h2⟩
  refine ⟨by simp [Jet2.map, h0], fun t => c * f' t, ?_, by simp [Jet2.map, h1], ?_⟩
  · filter_upwards [hf'] with t ht; exact ht.const_mul c
  · simpa [Jet2.map, Complex.real_smul, mul_left_comm] using h2.const_mul c

theorem HasJet2At.finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {f : ι → ℝ → E} {j : ι → Jet2 E}
    (hf : ∀ i ∈ S, HasJet2At (f i) (j i)) :
    HasJet2At (fun t => ∑ i ∈ S, f i t) ⟨∑ i ∈ S, (j i).c0, ∑ i ∈ S, (j i).c1, ∑ i ∈ S, (j i).c2⟩ := by
  induction S using Finset.induction_on with
  | empty => simpa [Jet2.const] using HasJet2At.const (0 : E)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum := h1.add h2
    have hsum' : HasJet2At (fun t => ∑ i ∈ insert a s, f i t)
        ((j a).add ⟨∑ i ∈ s, (j i).c0, ∑ i ∈ s, (j i).c1, ∑ i ∈ s, (j i).c2⟩) :=
      hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Finset.sum_insert ha])
    simpa [Jet2.add, Finset.sum_insert ha] using hsum'

theorem HasJet2At.mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : ℝ → A} {jf jg : Jet2 A} (hf : HasJet2At f jf) (hg : HasJet2At g jg) :
    HasJet2At (fun t => f t * g t) (jf.mul jg) := by
  rcases hf with ⟨h10, f', hf', h11, h12⟩
  rcases hg with ⟨h20, g', hg', h21, h22⟩
  have hf0 : HasDerivAt f jf.c1 0 := h11 ▸ hf'.self_of_nhds
  have hg0 : HasDerivAt g jg.c1 0 := h21 ▸ hg'.self_of_nhds
  refine ⟨by simp [Jet2.mul, h10, h20], fun t => f' t * g t + f t * g' t, ?_,
    by simp [Jet2.mul, h10, h20, h11, h21], ?_⟩
  · filter_upwards [hf', hg'] with t ht1 ht2; exact ht1.mul ht2
  · have hder := (h12.mul hg0).add (hf0.mul h22)
    refine hder.congr_deriv ?_
    simp only [Jet2.mul, h10, h20, h11, h21, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    have h2x : ∀ x : A, (2 : ℝ) • x = x + x := fun x => by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    simp only [h2x]; abel

theorem HasJet2At.ofReal {f : ℝ → ℝ} {j : Jet2 ℝ} (hf : HasJet2At f j) :
    HasJet2At (fun t => (f t : ℂ)) j.ofReal := by
  rcases hf with ⟨h0, f', hf', h1, h2⟩
  refine ⟨by simp [Jet2.ofReal, Jet2.map, h0], fun t => (f' t : ℂ), ?_,
    by simp [Jet2.ofReal, Jet2.map, h1], ?_⟩
  · filter_upwards [hf'] with t ht; exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ht
  · simpa [Jet2.ofReal, Jet2.map] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h2

theorem HasJet2At.re {f : ℝ → ℂ} {j : Jet2 ℂ} (hf : HasJet2At f j) :
    HasJet2At (fun t => (f t).re) j.re := by
  rcases hf with ⟨h0, f', hf', h1, h2⟩
  refine ⟨by simp [Jet2.re, Jet2.map, h0], fun t => (f' t).re, ?_,
    by simp [Jet2.re, Jet2.map, h1], ?_⟩
  · filter_upwards [hf'] with t ht; exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht
  · simpa [Jet2.re, Jet2.map] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h2

theorem HasJet2At.conjJet {f : ℝ → ℂ} {j : Jet2 ℂ} (hf : HasJet2At f j) :
    HasJet2At (fun t => star (f t)) j.conjJet := by
  rcases hf with ⟨h0, f', hf', h1, h2⟩
  refine ⟨by simp [Jet2.conjJet, Jet2.map, h0], fun t => star (f' t), ?_,
    by simp [Jet2.conjJet, Jet2.map, h1], ?_⟩
  · filter_upwards [hf'] with t ht; exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht
  · simpa [Jet2.conjJet, Jet2.map, Complex.real_smul, map_ofNat] using
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h2

theorem HasJet2At.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} {j : Jet2 E} (hf : HasJet2At f j) :
    HasJet2At (fun t => L (f t)) (j.map L) := by
  rcases hf with ⟨h0, f', hf', h1, h2⟩
  refine ⟨by simp [Jet2.map, h0], fun t => L (f' t), ?_, by simp [Jet2.map, h1], ?_⟩
  · filter_upwards [hf'] with t ht; exact L.hasFDerivAt.comp_hasDerivAt t ht
  · simpa [Jet2.map, map_smul] using L.hasFDerivAt.comp_hasDerivAt 0 h2

/-- Exact scalar `invSqrt` jet rule: if `HasJet2At C jC` and `0 < 1 + jC.c0`, then
`HasJet2At (fun t => (Real.sqrt (1 + C t))⁻¹) jC.invSqrt`. -/
theorem HasJet2At.invSqrt {C : ℝ → ℝ} {jC : Jet2 ℝ} (hC : HasJet2At C jC) (hpos : 0 < 1 + jC.c0) :
    HasJet2At (fun t => (Real.sqrt (1 + C t))⁻¹) jC.invSqrt := by
  rcases hC with ⟨hC0, C', hC', hC'0, hC''⟩
  have hC_cont : ContinuousAt C 0 := hC'.self_of_nhds.continuousAt
  have hpos_ev : ∀ᶠ t in 𝓝 0, 0 < 1 + C t :=
    (continuousAt_const.add hC_cont).eventually (lt_mem_nhds (by simpa [hC0] using hpos))
  have hinv_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt (fun x : ℝ => (Real.sqrt x)⁻¹) (-(1 / 2 : ℝ) * ((Real.sqrt u)⁻¹) ^ 3) u := by
    intro u hu
    have hs := Real.hasDerivAt_sqrt hu.ne'
    have hne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    refine (hs.inv hne).congr_deriv ?_
    field_simp [hne]
  let g (t : ℝ) : ℝ := (Real.sqrt (1 + C t))⁻¹
  let g' (t : ℝ) : ℝ := -(1 / 2 : ℝ) * (g t) ^ 3 * C' t
  have hg_ev : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t := by
    filter_upwards [hC', hpos_ev] with t ht hpt
    have h1 : HasDerivAt (fun x => 1 + C x) (C' t) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ht).congr_deriv (zero_add _)
    change HasDerivAt ((fun x : ℝ => (Real.sqrt x)⁻¹) ∘ (fun x => 1 + C x)) (g' t) t
    exact ((hinv_deriv hpt).comp t h1).congr_deriv (by dsimp only [g, g'])
  have hg0 : HasDerivAt g (g' 0) 0 := hg_ev.self_of_nhds
  have hg3 : HasDerivAt (fun t => (g t) ^ 3) (3 * (g 0) ^ 2 * g' 0) 0 := by
    simpa [mul_assoc] using hg0.pow 3
  have hg'' : HasDerivAt g' (-(1 / 2 : ℝ) * (3 * (g 0) ^ 2 * g' 0) * C' 0 + (-(1 / 2 : ℝ) * (g 0) ^ 3) * ((2 : ℝ) • jC.c2)) 0 := by
    have h1 := (hg3.const_mul (-(1 / 2 : ℝ))).mul hC''
    exact h1.congr_deriv (by ring)
  refine ⟨by simp [Jet2.invSqrt, hC0], g', hg_ev, by simp [Jet2.invSqrt, g', g, hC0, hC'0], ?_⟩
  refine hg''.congr_deriv ?_
  dsimp only [Jet2.invSqrt, g', g]
  rw [hC0, hC'0, smul_eq_mul, smul_eq_mul]; ring

/-- If `f - g` is locally constant near `0`, then `f` and `g` have the EXACT SAME `c1` and `c2` jets! -/
theorem HasJet2At.c1_c2_eq_of_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {jf jg : Jet2 E} {c : E}
    (hf : HasJet2At f jf) (hg : HasJet2At g jg) (hsub : ∀ᶠ t in 𝓝 0, f t - g t = c) :
    jf.c1 = jg.c1 ∧ jf.c2 = jg.c2 := by
  have h1 : HasJet2At (fun t => f t - g t) (jf.sub jg) := hf.sub hg
  have h2 : HasJet2At (fun t => f t - g t) (Jet2.const c) := (HasJet2At.const c).congr_of_eventuallyEq hsub
  have heq := h1.unique h2
  have h1' : jf.c1 - jg.c1 = 0 := congrArg Jet2.c1 heq
  have h2' : jf.c2 - jg.c2 = 0 := congrArg Jet2.c2 heq
  exact ⟨sub_eq_zero.mp h1', sub_eq_zero.mp h2'⟩

/-- **Exact Link Between `ContDiffAt ℝ 2` and `HasJet2At` Along Any Line `t ↦ F (ξ + t • v)`:** -/
theorem HasJet2At.of_contDiffAt_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {ξ : E} (hΦ : ContDiffAt ℝ 2 Φ ξ) (v : E) :
    HasJet2At (fun t : ℝ => Φ (ξ + t • v))
      ⟨Φ ξ, fderiv ℝ Φ ξ v, (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) ξ v v⟩ := by
  let γ (t : ℝ) : E := ξ + t • v
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t =>
    ((hasDerivAt_const t ξ).add ((hasDerivAt_id t).smul_const v)).congr_deriv (by simp)
  have hγ_cont : ContinuousAt γ 0 := (hγ_deriv 0).continuousAt
  have hγ0 : γ 0 = ξ := by simp [γ]
  have hΦ_ev : ∀ᶠ y in 𝓝 ξ, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by decide : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun y hy => hy.differentiableAt (by decide)
  have hcomp_ev : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => Φ (γ s)) (fderiv ℝ Φ (γ t) v) t := by
    filter_upwards [hγ_cont.eventually (hγ0 ▸ hΦ_ev)] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hΦ'_diff : DifferentiableAt ℝ (fderiv ℝ Φ) ξ :=
    (hΦ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have hder_f' : HasDerivAt (fun t => fderiv ℝ Φ (γ t) v) (fderiv ℝ (fderiv ℝ Φ) ξ v v) 0 := by
    have h1 : HasDerivAt (fun t => fderiv ℝ Φ (γ t)) (fderiv ℝ (fderiv ℝ Φ) ξ v) 0 := by
      have hΦ' : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) ξ) (γ 0) := by
        rw [hγ0]; exact hΦ'_diff.hasFDerivAt
      exact hΦ'.comp_hasDerivAt 0 (hγ_deriv 0)
    exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt 0 h1
  refine ⟨by simp [γ], fun t => fderiv ℝ Φ (γ t) v, hcomp_ev, by simp [γ], ?_⟩
  simpa [smul_smul] using hder_f'

/-- **Real Polarization Return (`‖D²Φ(ξ)‖ ≤ 4 M`):**
works in ANY real normed space (no parallelogram law needed!), using symmetry of `fderiv ℝ (fderiv ℝ Φ) ξ`
from `ContDiffAt ℝ 2 Φ ξ`. -/
theorem norm_fderiv2_le_of_diag_jet2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {ξ : E} (hΦ : ContDiffAt ℝ 2 Φ ξ) {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ v : E, ∃ j : Jet2 F, HasJet2At (fun t : ℝ => Φ (ξ + t • v)) j ∧ ‖j.c2‖ ≤ M * ‖v‖ ^ 2) :
    ‖fderiv ℝ (fderiv ℝ Φ) ξ‖ ≤ 4 * M := by
  let B : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ Φ) ξ
  have hsymm : ∀ v w : E, B v w = B w v := fun v w => hΦ.isSymmSndFDerivAt (by simp) v w
  have hdiag_B : ∀ v : E, ‖B v v‖ ≤ 2 * M * ‖v‖ ^ 2 := fun v => by
    obtain ⟨j, hj, hjb⟩ := hdiag v
    have heq := (HasJet2At.of_contDiffAt_two hΦ v).unique hj
    have hc2 : (1 / 2 : ℝ) • B v v = j.c2 := congrArg Jet2.c2 heq
    have hB_eq : B v v = (2 : ℝ) • j.c2 := by rw [← hc2, smul_smul]; norm_num
    rw [hB_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hbil : ∀ v w : E, ‖B v w‖ ≤ 4 * M * ‖v‖ * ‖w‖ := fun v w => by
    by_cases hv : v = 0
    · subst hv; simp
    by_cases hw : w = 0
    · subst hw; simp
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let uv : E := ‖v‖⁻¹ • v
    let uw : E := ‖w‖⁻¹ • w
    have huv : ‖uv‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']
    have huw : ‖uw‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwp), inv_mul_cancel₀ hwp.ne']
    have hpol : B uv uw = (1 / 4 : ℝ) • (B (uv + uw) (uv + uw) - B (uv - uw) (uv - uw)) := by
      simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, hsymm uw uv]
      have h4 : B uv uv + B uv uw + (B uv uw + B uw uw) - (B uv uv - B uv uw - (B uv uw - B uw uw)) =
          (4 : ℝ) • B uv uw := by
        rw [show (4 : ℝ) • B uv uw = B uv uw + B uv uw + B uv uw + B uv uw by
          rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]]
        abel
      rw [h4, smul_smul]; norm_num
    have hunit : ‖B uv uw‖ ≤ 4 * M := by
      rw [hpol, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have h1 : ‖uv + uw‖ ≤ 2 := (norm_add_le _ _).trans (by rw [huv, huw]; norm_num)
      have h2 : ‖uv - uw‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [huv, huw]; norm_num)
      have hb1 : ‖B (uv + uw) (uv + uw)‖ ≤ 8 * M :=
        (hdiag_B (uv + uw)).trans (by
          have hsq : ‖uv + uw‖ ^ 2 ≤ 4 := by nlinarith [h1, norm_nonneg (uv + uw)]
          nlinarith [hM, hsq])
      have hb2 : ‖B (uv - uw) (uv - uw)‖ ≤ 8 * M :=
        (hdiag_B (uv - uw)).trans (by
          have hsq : ‖uv - uw‖ ^ 2 ≤ 4 := by nlinarith [h2, norm_nonneg (uv - uw)]
          nlinarith [hM, hsq])
      have hsub := (norm_sub_le _ _).trans (add_le_add hb1 hb2)
      linarith
    have hscale : B v w = (‖v‖ * ‖w‖) • B uv uw := by
      have hv_eq : v = ‖v‖ • uv := by dsimp only [uv]; rw [smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
      have hw_eq : w = ‖w‖ • uw := by dsimp only [uw]; rw [smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
      conv_lhs => rw [hv_eq, hw_eq]
      simp [map_smul, smul_smul, mul_comm]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hvp hwp)]
    nlinarith [mul_pos hvp hwp]
  refine ContinuousLinearMap.opNorm_le_bound B (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound (B v) (by positivity) fun w => ?_
  exact (hbil v w).trans_eq (by ring)

end RealJet2

/-! ### Section 2: `HsKJet2` Algebra and Mode-`0` Internal Contractions -/

section HsKJet2Algebra

/-- A `Jet2`-valued `k`-variable `H^s` coefficient array. -/
abbrev HsKJet2 (k : ℕ) := Jet2 ((Fin k → ℕ) → ℂ)

def IsHsKJet2 (s : ℕ) {k : ℕ} (F : HsKJet2 k) : Prop :=
  IsHsK s F.c0 ∧ IsHsK s F.c1 ∧ IsHsK s F.c2

def hsKJet2Norm (s : ℕ) {k : ℕ} (F : HsKJet2 k) : ℝ :=
  hsKNorm s F.c0 + hsKNorm s F.c1 + hsKNorm s F.c2

def hsKJet2Eval (lam : ℝ) {k : ℕ} (F : HsKJet2 k) (xs : Fin k → ℝ) : Jet2 ℂ :=
  ⟨hsKEval lam F.c0 xs, hsKEval lam F.c1 xs, hsKEval lam F.c2 xs⟩

theorem hsKJet2Norm_nonneg (s : ℕ) {k : ℕ} (F : HsKJet2 k) : 0 ≤ hsKJet2Norm s F := by
  unfold hsKJet2Norm; exact add_nonneg (add_nonneg (hsKNorm_nonneg s _) (hsKNorm_nonneg s _)) (hsKNorm_nonneg s _)

def hsKJet2Const {k : ℕ} (c : Jet2 ℂ) : HsKJet2 k :=
  ⟨hsKConst c.c0, hsKConst c.c1, hsKConst c.c2⟩

theorem hsKJet2_const (s k : ℕ) (c : Jet2 ℂ) :
    IsHsKJet2 s (hsKJet2Const (k := k) c) ∧ hsKJet2Norm s (hsKJet2Const (k := k) c) = c.sumNorm := by
  refine ⟨⟨(hsK_const s k c.c0).1, (hsK_const s k c.c1).1, (hsK_const s k c.c2).1⟩, ?_⟩
  simp only [hsKJet2Norm, hsKJet2Const, Jet2.sumNorm, (hsK_const s k _).2]

theorem hsKJet2Eval_const (lam : ℝ) {k : ℕ} (c : Jet2 ℂ) (xs : Fin k → ℝ) :
    hsKJet2Eval lam (hsKJet2Const (k := k) c) xs = c := by
  ext <;> simp [hsKJet2Eval, hsKJet2Const, hsKEval_const]

theorem hsKJet2_add (s : ℕ) {k : ℕ} {F G : HsKJet2 k} (hF : IsHsKJet2 s F) (hG : IsHsKJet2 s G) :
    IsHsKJet2 s (F.add G) ∧ hsKJet2Norm s (F.add G) ≤ hsKJet2Norm s F + hsKJet2Norm s G := by
  have h0 := hsK_add s hF.1 hG.1
  have h1 := hsK_add s hF.2.1 hG.2.1
  have h2 := hsK_add s hF.2.2 hG.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  change hsKNorm s (fun n => F.c0 n + G.c0 n) + hsKNorm s (fun n => F.c1 n + G.c1 n) + hsKNorm s (fun n => F.c2 n + G.c2 n) ≤
    hsKNorm s F.c0 + hsKNorm s F.c1 + hsKNorm s F.c2 + (hsKNorm s G.c0 + hsKNorm s G.c1 + hsKNorm s G.c2)
  linarith [h0.2, h1.2, h2.2]

theorem hsKJet2_sub (s : ℕ) {k : ℕ} {F G : HsKJet2 k} (hF : IsHsKJet2 s F) (hG : IsHsKJet2 s G) :
    IsHsKJet2 s (F.sub G) ∧ hsKJet2Norm s (F.sub G) ≤ hsKJet2Norm s F + hsKJet2Norm s G := by
  have h0 := hsK_sub s hF.1 hG.1
  have h1 := hsK_sub s hF.2.1 hG.2.1
  have h2 := hsK_sub s hF.2.2 hG.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  change hsKNorm s (fun n => F.c0 n - G.c0 n) + hsKNorm s (fun n => F.c1 n - G.c1 n) + hsKNorm s (fun n => F.c2 n - G.c2 n) ≤
    hsKNorm s F.c0 + hsKNorm s F.c1 + hsKNorm s F.c2 + (hsKNorm s G.c0 + hsKNorm s G.c1 + hsKNorm s G.c2)
  linarith [h0.2, h1.2, h2.2]

def hsKJet2Smul (c : ℂ) {k : ℕ} (F : HsKJet2 k) : HsKJet2 k :=
  ⟨fun n => c * F.c0 n, fun n => c * F.c1 n, fun n => c * F.c2 n⟩

theorem hsKJet2_smul (s : ℕ) (c : ℂ) {k : ℕ} {F : HsKJet2 k} (hF : IsHsKJet2 s F) :
    IsHsKJet2 s (hsKJet2Smul c F) ∧ hsKJet2Norm s (hsKJet2Smul c F) = ‖c‖ * hsKJet2Norm s F := by
  have h0 := hsK_smul s c hF.1
  have h1 := hsK_smul s c hF.2.1
  have h2 := hsK_smul s c hF.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2Smul; rw [h0.2, h1.2, h2.2]; ring

def hsKJet2Conj {k : ℕ} (F : HsKJet2 k) : HsKJet2 k :=
  ⟨fun n => star (F.c0 n), fun n => star (F.c1 n), fun n => star (F.c2 n)⟩

theorem hsKJet2_conj (s : ℕ) {k : ℕ} {F : HsKJet2 k} (hF : IsHsKJet2 s F) :
    IsHsKJet2 s (hsKJet2Conj F) ∧ hsKJet2Norm s (hsKJet2Conj F) = hsKJet2Norm s F := by
  have h0 := hsK_conj s hF.1
  have h1 := hsK_conj s hF.2.1
  have h2 := hsK_conj s hF.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2Conj; rw [h0.2, h1.2, h2.2]

def hsKJet2Re {k : ℕ} (F : HsKJet2 k) : HsKJet2 k :=
  ⟨hsKRe F.c0, hsKRe F.c1, hsKRe F.c2⟩

theorem hsKJet2_re (s : ℕ) {k : ℕ} {F : HsKJet2 k} (hF : IsHsKJet2 s F) :
    IsHsKJet2 s (hsKJet2Re F) ∧ hsKJet2Norm s (hsKJet2Re F) ≤ hsKJet2Norm s F := by
  have h0 := hsK_re s hF.1
  have h1 := hsK_re s hF.2.1
  have h2 := hsK_re s hF.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2Re; linarith [h0.2, h1.2, h2.2]

theorem hsKJet2_finset_sum {ι : Type*} (S : Finset ι) (s : ℕ) {k : ℕ} (f : ι → HsKJet2 k)
    (hf : ∀ i ∈ S, IsHsKJet2 s (f i)) :
    let F : HsKJet2 k := ⟨fun n => ∑ i ∈ S, (f i).c0 n, fun n => ∑ i ∈ S, (f i).c1 n, fun n => ∑ i ∈ S, (f i).c2 n⟩
    IsHsKJet2 s F ∧ hsKJet2Norm s F ≤ ∑ i ∈ S, hsKJet2Norm s (f i) := by
  have h0 := hsK_finset_sum S s (fun i => (f i).c0) (fun i hi => (hf i hi).1)
  have h1 := hsK_finset_sum S s (fun i => (f i).c1) (fun i hi => (hf i hi).2.1)
  have h2 := hsK_finset_sum S s (fun i => (f i).c2) (fun i hi => (hf i hi).2.2)
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm; simp only [Finset.sum_add_distrib]; linarith [h0.2, h1.2, h2.2]

/-- Truncated convolution product in `HsKJet2 k` using `hsKMul`. -/
def hsKJet2Mul {lam : ℝ} (hl : 0 < lam) {k : ℕ} (F G : HsKJet2 k) : HsKJet2 k :=
  ⟨hsKMul hl F.c0 G.c0,
   fun n => hsKMul hl F.c1 G.c0 n + hsKMul hl F.c0 G.c1 n,
   fun n => hsKMul hl F.c2 G.c0 n + hsKMul hl F.c1 G.c1 n + hsKMul hl F.c0 G.c2 n⟩

theorem hsKJet2_mul {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {F G : HsKJet2 k} (hF : IsHsKJet2 s F) (hG : IsHsKJet2 s G) :
    IsHsKJet2 s (hsKJet2Mul hl F G) ∧
    hsKJet2Norm s (hsKJet2Mul hl F G) ≤ hsKAlgConst lam s k * hsKJet2Norm s F * hsKJet2Norm s G := by
  have h00 := hsK_mul hl hs hF.1 hG.1
  have h10 := hsK_mul hl hs hF.2.1 hG.1
  have h01 := hsK_mul hl hs hF.1 hG.2.1
  have h20 := hsK_mul hl hs hF.2.2 hG.1
  have h11 := hsK_mul hl hs hF.2.1 hG.2.1
  have h02 := hsK_mul hl hs hF.1 hG.2.2
  have hc1 := hsK_add s h10.1 h01.1
  have hc2a := hsK_add s h20.1 h11.1
  have hc2 := hsK_add s hc2a.1 h02.1
  refine ⟨⟨h00.1, hc1.1, hc2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2Mul
  have hK : 0 ≤ hsKAlgConst lam s k := (hsKAlgConst_pos hl s k).le
  have hnn : 0 ≤ hsKAlgConst lam s k * (hsKNorm s F.c1 * hsKNorm s G.c2 + hsKNorm s F.c2 * hsKNorm s G.c1 + hsKNorm s F.c2 * hsKNorm s G.c2) :=
    mul_nonneg hK (add_nonneg (add_nonneg (mul_nonneg (hsKNorm_nonneg s _) (hsKNorm_nonneg s _))
      (mul_nonneg (hsKNorm_nonneg s _) (hsKNorm_nonneg s _))) (mul_nonneg (hsKNorm_nonneg s _) (hsKNorm_nonneg s _)))
  have hsum : hsKNorm s (hsKMul hl F.c0 G.c0) +
      hsKNorm s (fun n => hsKMul hl F.c1 G.c0 n + hsKMul hl F.c0 G.c1 n) +
      hsKNorm s (fun n => hsKMul hl F.c2 G.c0 n + hsKMul hl F.c1 G.c1 n + hsKMul hl F.c0 G.c2 n) ≤
      hsKAlgConst lam s k * (hsKNorm s F.c0 * hsKNorm s G.c0 + hsKNorm s F.c1 * hsKNorm s G.c0 +
        hsKNorm s F.c0 * hsKNorm s G.c1 + hsKNorm s F.c2 * hsKNorm s G.c0 +
        hsKNorm s F.c1 * hsKNorm s G.c1 + hsKNorm s F.c0 * hsKNorm s G.c2) := by
    linarith [h00.2, h10.2, h01.2, h20.2, h11.2, h02.2, hc1.2, hc2a.2, hc2.2]
  linarith

theorem hsKJet2Eval_mul {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {F G : HsKJet2 k} (hF : IsHsKJet2 s F) (hG : IsHsKJet2 s G)
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKJet2Eval lam (hsKJet2Mul hl F G) xs = (hsKJet2Eval lam F xs).mul (hsKJet2Eval lam G xs) := by
  have hs2 : 2 ≤ s := by omega
  ext
  · exact hsKEval_mul hl hs hF.1 hG.1 hxs
  · dsimp only [hsKJet2Eval, hsKJet2Mul, Jet2.mul]
    rw [hsKEval_add hl hs2 (hsK_mul hl hs hF.2.1 hG.1).1 (hsK_mul hl hs hF.1 hG.2.1).1 hxs,
      hsKEval_mul hl hs hF.2.1 hG.1 hxs, hsKEval_mul hl hs hF.1 hG.2.1 hxs]
  · dsimp only [hsKJet2Eval, hsKJet2Mul, Jet2.mul]
    have h20 := hsK_mul hl hs hF.2.2 hG.1
    have h11 := hsK_mul hl hs hF.2.1 hG.2.1
    have h02 := hsK_mul hl hs hF.1 hG.2.2
    rw [hsKEval_add hl hs2 (hsK_add s h20.1 h11.1).1 h02.1 hxs,
      hsKEval_add hl hs2 h20.1 h11.1 hxs,
      hsKEval_mul hl hs hF.2.2 hG.1 hxs, hsKEval_mul hl hs hF.2.1 hG.2.1 hxs, hsKEval_mul hl hs hF.1 hG.2.2 hxs]

/-- Exact `HsKJet2` inverse square root `(1 + C)^{-1/2}`:
`g0 = hsKInvSqrt C.c0`, `g1 = -(1/2) g0³ C.c1`, `g2 = (3/8) g0⁵ C.c1² - (1/2) g0³ C.c2`. -/
def hsKJet2InvSqrt {lam : ℝ} (hl : 0 < lam) {k : ℕ} (C : HsKJet2 k) : HsKJet2 k :=
  let g0 := hsKInvSqrt hl C.c0
  let g2 := hsKMul hl g0 g0
  let g3 := hsKMul hl g0 g2
  let g5 := hsKMul hl g2 g3
  let c1Sq := hsKMul hl C.c1 C.c1
  ⟨g0,
   fun n => ((-(1 / 2 : ℝ) : ℂ) * hsKMul hl g3 C.c1 n),
   fun n => ((3 / 8 : ℝ) : ℂ) * hsKMul hl g5 c1Sq n - ((1 / 2 : ℝ) : ℂ) * hsKMul hl g3 C.c2 n⟩

theorem hsKJet2_invSqrt_bound {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {C : HsKJet2 k} (hC : IsHsKJet2 s C)
    (hsmall : hsKAlgConst lam s k * hsKNorm s C.c0 ≤ 1 / 4) :
    let K := hsKAlgConst lam s k
    IsHsKJet2 s (hsKJet2InvSqrt hl C) ∧
    hsKJet2Norm s (hsKJet2InvSqrt hl C) ≤
      2 + 4 * K ^ 3 * hsKNorm s C.c1 + 12 * K ^ 6 * hsKNorm s C.c1 ^ 2 + 4 * K ^ 3 * hsKNorm s C.c2 := by
  intro K
  have hK : 0 < K := hsKAlgConst_pos hl s k
  let g0 := hsKInvSqrt hl C.c0
  let g2 := hsKMul hl g0 g0
  let g3 := hsKMul hl g0 g2
  let g5 := hsKMul hl g2 g3
  let c1Sq := hsKMul hl C.c1 C.c1
  have hg0 : IsHsK s g0 ∧ hsKNorm s g0 ≤ 2 := hsK_invSqrt_bound hl hs hC.1 hsmall
  have hg2 : IsHsK s g2 ∧ hsKNorm s g2 ≤ K * hsKNorm s g0 * hsKNorm s g0 := hsK_mul hl hs hg0.1 hg0.1
  have hg3 : IsHsK s g3 ∧ hsKNorm s g3 ≤ K * hsKNorm s g0 * hsKNorm s g2 := hsK_mul hl hs hg0.1 hg2.1
  have hg5 : IsHsK s g5 ∧ hsKNorm s g5 ≤ K * hsKNorm s g2 * hsKNorm s g3 := hsK_mul hl hs hg2.1 hg3.1
  have hc1Sq : IsHsK s c1Sq ∧ hsKNorm s c1Sq ≤ K * hsKNorm s C.c1 * hsKNorm s C.c1 := hsK_mul hl hs hC.2.1 hC.2.1
  have hg3c1 := hsK_mul hl hs hg3.1 hC.2.1
  have hg5c1 := hsK_mul hl hs hg5.1 hc1Sq.1
  have hg3c2 := hsK_mul hl hs hg3.1 hC.2.2
  have h1 := hsK_smul s ((-(1 / 2 : ℝ) : ℂ)) hg3c1.1
  have h2a := hsK_smul s ((3 / 8 : ℝ) : ℂ) hg5c1.1
  have h2b := hsK_smul s ((1 / 2 : ℝ) : ℂ) hg3c2.1
  have h2 := hsK_sub s h2a.1 h2b.1
  refine ⟨⟨hg0.1, h1.1, h2.1⟩, ?_⟩
  have hng2 : hsKNorm s g2 ≤ 4 * K := by
    calc _ ≤ K * hsKNorm s g0 * hsKNorm s g0 := hg2.2
      _ ≤ K * 2 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hg0.2 hK.le) hg0.2 (hsKNorm_nonneg s _) (by positivity)
      _ = 4 * K := by ring
  have hng3 : hsKNorm s g3 ≤ 8 * K ^ 2 := by
    calc _ ≤ K * hsKNorm s g0 * hsKNorm s g2 := hg3.2
      _ ≤ K * 2 * (4 * K) := mul_le_mul (mul_le_mul_of_nonneg_left hg0.2 hK.le) hng2 (hsKNorm_nonneg s _) (by positivity)
      _ = 8 * K ^ 2 := by ring
  have hng5 : hsKNorm s g5 ≤ 32 * K ^ 4 := by
    calc _ ≤ K * hsKNorm s g2 * hsKNorm s g3 := hg5.2
      _ ≤ K * (4 * K) * (8 * K ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left hng2 hK.le) hng3 (hsKNorm_nonneg s _) (by positivity)
      _ = 32 * K ^ 4 := by ring
  have hnc1 : hsKNorm s (fun n => ((-(1 / 2 : ℝ) : ℂ) * hsKMul hl g3 C.c1 n)) ≤ 4 * K ^ 3 * hsKNorm s C.c1 := by
    rw [h1.2, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hb : hsKNorm s (hsKMul hl g3 C.c1) ≤ K * (8 * K ^ 2) * hsKNorm s C.c1 :=
      hg3c1.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hng3 hK.le) (hsKNorm_nonneg s _))
    linarith
  have hnc2a : hsKNorm s (fun n => ((3 / 8 : ℝ) : ℂ) * hsKMul hl g5 c1Sq n) ≤ 12 * K ^ 6 * hsKNorm s C.c1 ^ 2 := by
    rw [h2a.2, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    have hb : hsKNorm s (hsKMul hl g5 c1Sq) ≤ K * (32 * K ^ 4) * (K * hsKNorm s C.c1 * hsKNorm s C.c1) :=
      hg5c1.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hng5 hK.le) hc1Sq.2 (hsKNorm_nonneg s _) (by positivity))
    nlinarith
  have hnc2b : hsKNorm s (fun n => ((1 / 2 : ℝ) : ℂ) * hsKMul hl g3 C.c2 n) ≤ 4 * K ^ 3 * hsKNorm s C.c2 := by
    rw [h2b.2, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hb : hsKNorm s (hsKMul hl g3 C.c2) ≤ K * (8 * K ^ 2) * hsKNorm s C.c2 :=
      hg3c2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hng3 hK.le) (hsKNorm_nonneg s _))
    linarith
  unfold hsKJet2Norm hsKJet2InvSqrt; dsimp only
  linarith [hg0.2, h2.2, hnc1, hnc2a, hnc2b]

theorem hsKJet2Eval_invSqrt {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {C : HsKJet2 k} (hC : IsHsKJet2 s C)
    (hsmall : hsKAlgConst lam s k * hsKNorm s C.c0 ≤ 1 / 4)
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hreal : (hsKEval lam C.c0 xs).im = 0 ∧ (hsKEval lam C.c1 xs).im = 0 ∧ (hsKEval lam C.c2 xs).im = 0) :
    hsKJet2Eval lam (hsKJet2InvSqrt hl C) xs = ((hsKJet2Eval lam C xs).re.invSqrt).ofReal := by
  have hs2 : 2 ≤ s := by omega
  have hg0 := hsK_invSqrt_bound hl hs hC.1 hsmall
  have hg2 := hsK_mul hl hs hg0.1 hg0.1
  have hg3 := hsK_mul hl hs hg0.1 hg2.1
  have hg5 := hsK_mul hl hs hg2.1 hg3.1
  have hc1Sq := hsK_mul hl hs hC.2.1 hC.2.1
  have hg3c1 := hsK_mul hl hs hg3.1 hC.2.1
  have hg5c1 := hsK_mul hl hs hg5.1 hc1Sq.1
  have hg3c2 := hsK_mul hl hs hg3.1 hC.2.2
  have hev0 : hsKEval lam (hsKInvSqrt hl C.c0) xs = (((Real.sqrt (1 + (hsKEval lam C.c0 xs).re))⁻¹ : ℝ) : ℂ) :=
    hsKEval_invSqrt hl hs hC.1 hsmall hxs hreal.1
  have hev_c1 : hsKEval lam C.c1 xs = (((hsKEval lam C.c1 xs).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hreal.2.1])
  have hev_c2 : hsKEval lam C.c2 xs = (((hsKEval lam C.c2 xs).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hreal.2.2])
  ext
  · simpa [hsKJet2Eval, hsKJet2InvSqrt, Jet2.ofReal, Jet2.re, Jet2.map, Jet2.invSqrt] using hev0
  · dsimp only [hsKJet2Eval, hsKJet2InvSqrt, Jet2.ofReal, Jet2.re, Jet2.map, Jet2.invSqrt]
    rw [hsKEval_smul, hsKEval_mul hl hs hg3.1 hC.2.1 hxs, hsKEval_mul hl hs hg0.1 hg2.1 hxs,
      hsKEval_mul hl hs hg0.1 hg0.1 hxs, hev0, hev_c1]
    simp only [Complex.ofReal_re]; push_cast; ring
  · dsimp only [hsKJet2Eval, hsKJet2InvSqrt, Jet2.ofReal, Jet2.re, Jet2.map, Jet2.invSqrt]
    rw [hsKEval_sub hl hs2 (hsK_smul s _ hg5c1.1).1 (hsK_smul s _ hg3c2.1).1 hxs,
      hsKEval_smul, hsKEval_smul,
      hsKEval_mul hl hs hg5.1 hc1Sq.1 hxs, hsKEval_mul hl hs hg2.1 hg3.1 hxs,
      hsKEval_mul hl hs hg0.1 hg2.1 hxs, hsKEval_mul hl hs hg0.1 hg0.1 hxs,
      hsKEval_mul hl hs hC.2.1 hC.2.1 hxs, hsKEval_mul hl hs hg3.1 hC.2.2 hxs,
      hsKEval_mul hl hs hg0.1 hg2.1 hxs, hsKEval_mul hl hs hg0.1 hg0.1 hxs,
      hev0, hev_c1, hev_c2]
    simp only [Complex.ofReal_re]; push_cast; ring

/-- Componentwise pullback of `HsKJet2 m` along `φ : Fin m → Fin k`. -/
def hsKJet2Pullback {lam : ℝ} (hl : 0 < lam) {k m : ℕ} (φ : Fin m → Fin k) (F : HsKJet2 m) : HsKJet2 k :=
  ⟨hsKPullback hl φ F.c0, hsKPullback hl φ F.c1, hsKPullback hl φ F.c2⟩

theorem hsKJet2_pullback_bound {lam : ℝ} (hl : 0 < lam) {s k m : ℕ} (hs : 3 ≤ s)
    (φ : Fin m → Fin k) {F : HsKJet2 m} (hF : IsHsKJet2 s F) :
    IsHsKJet2 s (hsKJet2Pullback hl φ F) ∧
    hsKJet2Norm s (hsKJet2Pullback hl φ F) ≤ (hs1AlgConst lam s) ^ m * hsKJet2Norm s F := by
  have h0 := hsK_pullback_bound hl hs φ hF.1
  have h1 := hsK_pullback_bound hl hs φ hF.2.1
  have h2 := hsK_pullback_bound hl hs φ hF.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2Pullback; linarith [h0.2, h1.2, h2.2]

theorem hsKJet2Eval_pullback {lam : ℝ} (hl : 0 < lam) {s k m : ℕ} (hs : 3 ≤ s)
    (φ : Fin m → Fin k) {F : HsKJet2 m} (hF : IsHsKJet2 s F)
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKJet2Eval lam (hsKJet2Pullback hl φ F) xs = hsKJet2Eval lam F (fun i => xs (φ i)) := by
  ext
  · exact hsKEval_pullback hl hs φ hF.1 hxs
  · exact hsKEval_pullback hl hs φ hF.2.1 hxs
  · exact hsKEval_pullback hl hs φ hF.2.2 hxs

/-- Componentwise freezing of the first `r` coordinates of `HsKJet2 (r + k)` at `zs`. -/
def hsKJet2Freeze (lam : ℝ) {r k : ℕ} (F : HsKJet2 (r + k)) (zs : Fin r → ℝ) : HsKJet2 k :=
  ⟨hsKFreeze lam F.c0 zs, hsKFreeze lam F.c1 zs, hsKFreeze lam F.c2 zs⟩

theorem hsKJet2_freeze_bound {lam : ℝ} (hl : 0 < lam) {s r k : ℕ} (hs : 2 ≤ s)
    {F : HsKJet2 (r + k)} (hF : IsHsKJet2 s F)
    {zs : Fin r → ℝ} (hzs : ∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    IsHsKJet2 s (hsKJet2Freeze lam F zs) ∧
    hsKJet2Norm s (hsKJet2Freeze lam F zs) ≤ (Real.sqrt 2 * qHermiteConst lam) ^ r * hsKJet2Norm s F := by
  have h0 := hsK_freeze_bound hl hs hF.1 hzs
  have h1 := hsK_freeze_bound hl hs hF.2.1 hzs
  have h2 := hsK_freeze_bound hl hs hF.2.2 hzs
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2Freeze; linarith [h0.2, h1.2, h2.2]

theorem hsKJet2Eval_freeze {lam : ℝ} (hl : 0 < lam) {s r k : ℕ} (hs : 2 ≤ s)
    {F : HsKJet2 (r + k)} (hF : IsHsKJet2 s F)
    {zs : Fin r → ℝ} (hzs : ∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    {xs : Fin k → ℝ} (hxs : ∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKJet2Eval lam (hsKJet2Freeze lam F zs) xs = hsKJet2Eval lam F (Fin.append zs xs) := by
  ext
  · exact hsKEval_freeze hl hs hF.1 hzs hxs
  · exact hsKEval_freeze hl hs hF.2.1 hzs hxs
  · exact hsKEval_freeze hl hs hF.2.2 hzs hxs

/-- Componentwise reindexing of `HsKJet2`. -/
def hsKJet2Reindex {k k' : ℕ} (e : Fin k' ≃ Fin k) (F : HsKJet2 k) : HsKJet2 k' :=
  ⟨hsKReindex e F.c0, hsKReindex e F.c1, hsKReindex e F.c2⟩

theorem hsKJet2_reindex (s : ℕ) {k k' : ℕ} (e : Fin k' ≃ Fin k) {F : HsKJet2 k} (hF : IsHsKJet2 s F) :
    IsHsKJet2 s (hsKJet2Reindex e F) ∧ hsKJet2Norm s (hsKJet2Reindex e F) = hsKJet2Norm s F := by
  have h0 := hsK_reindex s e hF.1
  have h1 := hsK_reindex s e hF.2.1
  have h2 := hsK_reindex s e hF.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2Reindex; rw [h0.2, h1.2, h2.2]

theorem hsKJet2Eval_reindex (lam : ℝ) {k k' : ℕ} (e : Fin k' ≃ Fin k) (F : HsKJet2 k) (xs : Fin k' → ℝ) :
    hsKJet2Eval lam (hsKJet2Reindex e F) xs = hsKJet2Eval lam F (fun j => xs (e.symm j)) := by
  ext <;> exact hsKEval_reindex lam e _ xs

/-- Componentwise `liftOp1` on `HsKJet2 (k + 1)`. -/
def hsKJet2LiftOp1 {k : ℕ} (T : (ℕ → ℂ) → (ℕ → ℂ)) (F : HsKJet2 (k + 1)) : HsKJet2 (k + 1) :=
  ⟨liftOp1 T F.c0, liftOp1 T F.c1, liftOp1 T F.c2⟩

theorem hsKJet2_liftOp1_bound {s k : ℕ} (T : (ℕ → ℂ) → (ℕ → ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ f : ℕ → ℂ, IsHs1 s f → IsHs1 s (T f) ∧ hs1Norm s (T f) ≤ B * hs1Norm s f)
    {F : HsKJet2 (k + 1)} (hF : IsHsKJet2 s F) :
    IsHsKJet2 s (hsKJet2LiftOp1 T F) ∧ hsKJet2Norm s (hsKJet2LiftOp1 T F) ≤ B * hsKJet2Norm s F := by
  have h0 := liftOp1_hsK_bound T hB hT hF.1
  have h1 := liftOp1_hsK_bound T hB hT hF.2.1
  have h2 := liftOp1_hsK_bound T hB hT hF.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2LiftOp1; linarith [h0.2, h1.2, h2.2]

/-- Componentwise `liftOp2` on `HsKJet2 (k + 2)`. -/
def hsKJet2LiftOp2 {k : ℕ} (S : (ℕ → ℕ → ℂ) → (ℕ → ℂ)) (F : HsKJet2 (k + 2)) : HsKJet2 (k + 1) :=
  ⟨liftOp2 S F.c0, liftOp2 S F.c1, liftOp2 S F.c2⟩

theorem hsKJet2_liftOp2_bound {s k : ℕ} (S : (ℕ → ℕ → ℂ) → (ℕ → ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (S G) ∧ hs1Norm s (S G) ≤ B * hs2Norm s G)
    {F : HsKJet2 (k + 2)} (hF : IsHsKJet2 s F) :
    IsHsKJet2 s (hsKJet2LiftOp2 S F) ∧ hsKJet2Norm s (hsKJet2LiftOp2 S F) ≤ B * hsKJet2Norm s F := by
  have h0 := liftOp2_hsK_bound S hB hS hF.1
  have h1 := liftOp2_hsK_bound S hB hS hF.2.1
  have h2 := liftOp2_hsK_bound S hB hS hF.2.2
  refine ⟨⟨h0.1, h1.1, h2.1⟩, ?_⟩
  unfold hsKJet2Norm hsKJet2LiftOp2; linarith [h0.2, h1.2, h2.2]

/-- Slice coordinate `0` at mode `0`: maps `HsK s (k + 1)` into `HsK s k` contractively. -/
def hsKSliceZero {k : ℕ} (F : (Fin (k + 1) → ℕ) → ℂ) (n : Fin k → ℕ) : ℂ :=
  F (Fin.cons 0 n)

theorem hsK_sliceZero_bound (s : ℕ) {k : ℕ} {F : (Fin (k + 1) → ℕ) → ℂ} (hF : IsHsK s F) :
    IsHsK s (hsKSliceZero F) ∧ hsKNorm s (hsKSliceZero F) ≤ hsKNorm s F := by
  have hinj : Function.Injective (fun n : Fin k → ℕ => (Fin.cons (0 : ℕ) n : Fin (k + 1) → ℕ)) := fun a b hab => by
    funext j; simpa [Fin.cons_succ] using congrFun hab j.succ
  have hwt : ∀ n : Fin k → ℕ, hsKWeight s (Fin.cons 0 n) = hsKWeight s n := fun n => by
    unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
  have his : IsHsK s (hsKSliceZero F) := by
    unfold IsHsK hsKSliceZero
    exact (hF.comp_injective hinj).congr fun n => by simp [hwt]
  refine ⟨his, Real.sqrt_le_sqrt ?_⟩
  unfold hsKNormSq hsKSliceZero
  have hle : ∑' n : Fin k → ℕ, hsKWeight s n * ‖F (Fin.cons 0 n)‖ ^ 2 =
      ∑' n : Fin k → ℕ, (fun m => hsKWeight s m * ‖F m‖ ^ 2) (Fin.cons 0 n) :=
    tsum_congr fun n => by simp [hwt]
  rw [hle]
  exact Summable.tsum_le_tsum_of_inj (fun n => Fin.cons (0 : ℕ) n) hinj
    (fun _ _ => mul_nonneg (hsKWeight_pos s _).le (sq_nonneg _)) (fun _ => le_rfl) (hF.comp_injective hinj) hF

private theorem cons1_mem_Icc {lam : ℝ} {k : ℕ} {y : ℝ} {zs : Fin k → ℝ}
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hzs : ∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    ∀ j : Fin (k + 1), (Fin.cons y zs : Fin (k + 1) → ℝ) j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
  fun j => Fin.cases hy hzs j

private theorem cons2_mem_Icc {lam : ℝ} {k : ℕ} {x y : ℝ} {zs : Fin k → ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hzs : ∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    ∀ j : Fin (k + 2), (Fin.cons x (Fin.cons y zs : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) j ∈
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
  cons1_mem_Icc hx (cons1_mem_Icc hy hzs)

/-- Mode-`0` internal contraction via `opN ... 0` (ZERO `h` dependence!):
integrates coordinates `(0, 1)` against `∑_α ∑_a wtPM_pos(α, a) * F(coarseCentroid α, newCellRep a, ·)`. -/
def contractOpN0 {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (τ b : ℝ) {k : ℕ} (F : (Fin (k + 2) → ℕ) → ℂ) : (Fin k → ℕ) → ℂ :=
  hsKSliceZero (liftOp2 (opN hl hJ₀ hJ τ b 0) F)

theorem contractOpN0_eval {lam : ℝ} (hl : 0 < lam) {J₀ J s k : ℕ} (hs : 2 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (τ b : ℝ) {F : (Fin (k + 2) → ℕ) → ℂ} (hF : IsHsK s F)
    {zs : Fin k → ℝ} (hzs : ∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (contractOpN0 hl hJ₀ hJ τ b F) zs =
      ∑ α : Fin J₀, ∑ a : Fin J, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
        hsKEval lam F (Fin.cons (coarseCentroid hl hJ₀ α) (Fin.cons (newCellRep hl hJ a) zs)) := by
  have hEval_term : ∀ (α : Fin J₀) (a : Fin J),
      hsKEval lam F (Fin.cons (coarseCentroid hl hJ₀ α) (Fin.cons (newCellRep hl hJ a) zs)) =
      ∑' n : Fin k → ℕ,
        hs2Eval lam (fun p q => F (Fin.cons p (Fin.cons q n))) (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
        ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ) := fun α a => by
    let x := coarseCentroid hl hJ₀ α
    let y := newCellRep hl hJ a
    have hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := coarseCentroid_mem hl hJ₀ α
    have hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := newCellRep_mem hl hJ a
    have hall := cons2_mem_Icc hx hy hzs
    have hsumF := (hsK_eval_le hl hs hF hall).1.norm
    let E2 := (finCons2NatEquiv k).trans (Equiv.prodComm (ℕ × ℕ) (Fin k → ℕ))
    unfold hsKEval
    rw [← Equiv.tsum_eq E2.symm]
    have hE2_symm : ∀ p : (Fin k → ℕ) × (ℕ × ℕ), E2.symm p = Fin.cons p.2.1 (Fin.cons p.2.2 p.1) := fun p => by
      apply E2.injective; rw [E2.apply_symm_apply]
      ext <;> simp [E2, finCons2NatEquiv, finConsNatEquiv]
    have hrew : ∀ p : (Fin k → ℕ) × (ℕ × ℕ),
        F (E2.symm p) * ∏ j : Fin (k + 2), ((orthoQHermite lam (E2.symm p j)
          ((Fin.cons x (Fin.cons y zs : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) j) : ℝ) : ℂ) =
        (F (Fin.cons p.2.1 (Fin.cons p.2.2 p.1)) *
          ((orthoQHermite lam p.2.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2.2 y : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ) := fun p => by
      rw [hE2_symm p, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp [mul_assoc]
    have hsumE : Summable (fun p : (Fin k → ℕ) × (ℕ × ℕ) =>
        (F (Fin.cons p.2.1 (Fin.cons p.2.2 p.1)) *
          ((orthoQHermite lam p.2.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2.2 y : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ)) := by
      refine Summable.of_norm ?_
      exact (hsumF.comp_injective E2.symm.injective).congr fun p => by rw [← hrew p]; rfl
    rw [tsum_congr hrew]
    rw [hsumE.tsum_prod]
    refine tsum_congr fun n => ?_
    dsimp only; rw [tsum_mul_right]; rfl
  simp_rw [hEval_term, ← tsum_mul_left]
  -- Swap finite sums over `(α, a)` with `∑' n`:
  have hsum_term : ∀ (α : Fin J₀) (a : Fin J),
      Summable (fun n : Fin k → ℕ => ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
        (hs2Eval lam (fun p q => F (Fin.cons p (Fin.cons q n))) (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
          ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ))) := fun α a => by
    have hall := cons2_mem_Icc (coarseCentroid_mem hl hJ₀ α) (newCellRep_mem hl hJ a) hzs
    have h1 := (hsK_eval_le hl hs hF hall).1.norm
    let E2 := (finCons2NatEquiv k).trans (Equiv.prodComm (ℕ × ℕ) (Fin k → ℕ))
    have hE2_symm : ∀ p : (Fin k → ℕ) × (ℕ × ℕ), E2.symm p = Fin.cons p.2.1 (Fin.cons p.2.2 p.1) := fun p => by
      apply E2.injective; rw [E2.apply_symm_apply]
      ext <;> simp [E2, finCons2NatEquiv, finConsNatEquiv]
    have hsumE : Summable (fun p : (Fin k → ℕ) × (ℕ × ℕ) =>
        ‖F (Fin.cons p.2.1 (Fin.cons p.2.2 p.1)) *
          ((orthoQHermite lam p.2.1 (coarseCentroid hl hJ₀ α) : ℝ) : ℂ) *
          ((orthoQHermite lam p.2.2 (newCellRep hl hJ a) : ℝ) : ℂ)‖ *
        ‖∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ)‖) := by
      exact (h1.comp_injective E2.symm.injective).congr fun p => by
        dsimp only [Function.comp_def]
        rw [hE2_symm p, Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [norm_mul, mul_assoc]
    have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hsumE).2
    refine (Summable.of_norm ((houter.mul_left ‖((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ)‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_))
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    dsimp only; rw [tsum_mul_right]
    by_cases h0 : (∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)) = 0
    · simp [h0]
    · have hpos : 0 < ‖∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)‖ := norm_pos_iff.mpr h0
      have hslice_prod := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hsumE).1 n
      have hhs2 : Summable (fun pq : ℕ × ℕ => ‖F (Fin.cons pq.1 (Fin.cons pq.2 n)) *
          ((orthoQHermite lam pq.1 (coarseCentroid hl hJ₀ α) : ℝ) : ℂ) *
          ((orthoQHermite lam pq.2 (newCellRep hl hJ a) : ℝ) : ℂ)‖) :=
        (hslice_prod.mul_right (‖∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)‖)⁻¹).congr fun pq => by
          dsimp only; rw [mul_inv_cancel_right₀ hpos.ne']
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hhs2) hpos.le
  have hsum_inner : ∀ α : Fin J₀,
      (∑ a : Fin J, ∑' n : Fin k → ℕ, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
        (hs2Eval lam (fun p q => F (Fin.cons p (Fin.cons q n))) (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
          ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ))) =
      ∑' n : Fin k → ℕ, ∑ a : Fin J, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
        (hs2Eval lam (fun p q => F (Fin.cons p (Fin.cons q n))) (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
          ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)) := fun α =>
    (Summable.tsum_finsetSum fun a _ => hsum_term α a).symm
  simp_rw [hsum_inner]
  rw [← Summable.tsum_finsetSum fun α _ => summable_sum fun a _ => hsum_term α a]
  unfold hsKEval contractOpN0 hsKSliceZero liftOp2 opN
  refine tsum_congr fun n => ?_
  simp only [Fin.cons_zero, Fin.cons_succ, le_refl, ↓reduceIte, orthoQHermite_zero, Complex.ofReal_one, mul_one]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Mode-`0` internal contraction via `opM ... 0 α` (ZERO `h` dependence!):
integrates coordinate `0` against `∑_a (J₀ * wtPM_pos(α, a)) * F(newCellRep a, ·)`. -/
def contractOpM0 {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (τ b : ℝ) (α : Fin J₀) {k : ℕ} (F : (Fin (k + 1) → ℕ) → ℂ) : (Fin k → ℕ) → ℂ :=
  hsKSliceZero (liftOp1 (opM hl hJ₀ hJ τ b 0 α) F)

theorem contractOpM0_eval {lam : ℝ} (hl : 0 < lam) {J₀ J s k : ℕ} (hs : 2 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (τ b : ℝ) (α : Fin J₀) {F : (Fin (k + 1) → ℕ) → ℂ} (hF : IsHsK s F)
    {zs : Fin k → ℝ} (hzs : ∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (contractOpM0 hl hJ₀ hJ τ b α F) zs =
      ∑ a : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
        hsKEval lam F (Fin.cons (newCellRep hl hJ a) zs) := by
  have hEval_term : ∀ a : Fin J,
      hsKEval lam F (Fin.cons (newCellRep hl hJ a) zs) =
      ∑' n : Fin k → ℕ,
        hs1Eval lam (fun p => F (Fin.cons p n)) (newCellRep hl hJ a) *
        ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ) := fun a => by
    let y := newCellRep hl hJ a
    have hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := newCellRep_mem hl hJ a
    have hall := cons1_mem_Icc hy hzs
    have hsumF := (hsK_eval_le hl hs hF hall).1.norm
    let E1 := (finConsNatEquiv k).trans (Equiv.prodComm ℕ (Fin k → ℕ))
    unfold hsKEval
    rw [← Equiv.tsum_eq E1.symm]
    have hE1_symm : ∀ p : (Fin k → ℕ) × ℕ, E1.symm p = Fin.cons p.2 p.1 := fun p => by
      apply E1.injective; rw [E1.apply_symm_apply]
      ext <;> simp [E1, finConsNatEquiv]
    have hrew : ∀ p : (Fin k → ℕ) × ℕ,
        F (E1.symm p) * ∏ j : Fin (k + 1), ((orthoQHermite lam (E1.symm p j)
          ((Fin.cons y zs : Fin (k + 1) → ℝ) j) : ℝ) : ℂ) =
        (F (Fin.cons p.2 p.1) * ((orthoQHermite lam p.2 y : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ) := fun p => by
      rw [hE1_symm p, Fin.prod_univ_succ]; simp [mul_assoc]
    have hsumE : Summable (fun p : (Fin k → ℕ) × ℕ =>
        (F (Fin.cons p.2 p.1) * ((orthoQHermite lam p.2 y : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ)) := by
      refine Summable.of_norm ?_
      exact (hsumF.comp_injective E1.symm.injective).congr fun p => by rw [← hrew p]; rfl
    rw [tsum_congr hrew]
    rw [hsumE.tsum_prod]
    refine tsum_congr fun n => ?_
    dsimp only; rw [tsum_mul_right]; rfl
  simp_rw [hEval_term, ← tsum_mul_left]
  have hsum_term : ∀ a : Fin J,
      Summable (fun n : Fin k → ℕ => (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
        (hs1Eval lam (fun p => F (Fin.cons p n)) (newCellRep hl hJ a) *
          ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ))) := fun a => by
    let y := newCellRep hl hJ a
    have hy := newCellRep_mem hl hJ a
    have hall := cons1_mem_Icc hy hzs
    have h1 := (hsK_eval_le hl hs hF hall).1.norm
    let E1 := (finConsNatEquiv k).trans (Equiv.prodComm ℕ (Fin k → ℕ))
    have hE1_symm : ∀ p : (Fin k → ℕ) × ℕ, E1.symm p = Fin.cons p.2 p.1 := fun p => by
      apply E1.injective; rw [E1.apply_symm_apply]
      ext <;> simp [E1, finConsNatEquiv]
    have hsumE : Summable (fun p : (Fin k → ℕ) × ℕ =>
        ‖F (Fin.cons p.2 p.1) * ((orthoQHermite lam p.2 y : ℝ) : ℂ)‖ *
        ‖∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ)‖) := by
      exact (h1.comp_injective E1.symm.injective).congr fun p => by
        dsimp only [Function.comp_def, y]
        rw [hE1_symm p, Fin.prod_univ_succ]; simp [norm_mul, mul_assoc]
    have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hsumE).2
    refine Summable.of_norm ((houter.mul_left ‖(((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ)‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    dsimp only; rw [tsum_mul_right]
    by_cases h0 : (∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)) = 0
    · simp [h0]
    · have hpos : 0 < ‖∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)‖ := norm_pos_iff.mpr h0
      have hslice_prod := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hsumE).1 n
      have hhs1 : Summable (fun p : ℕ => ‖F (Fin.cons p n) * ((orthoQHermite lam p y : ℝ) : ℂ)‖) :=
        (hslice_prod.mul_right (‖∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)‖)⁻¹).congr fun p => by
          dsimp only; rw [mul_inv_cancel_right₀ hpos.ne']
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hhs1) hpos.le
  rw [← Summable.tsum_finsetSum fun a _ => hsum_term a]
  unfold hsKEval contractOpM0 hsKSliceZero liftOp1 opM
  refine tsum_congr fun n => ?_
  simp only [Fin.cons_zero, Fin.cons_succ, le_refl, ↓reduceIte, orthoQHermite_zero, Complex.ofReal_one, mul_one]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Exact evaluation of `liftOp2 (opN hl hJ₀ hJ τ b h)` at coordinate `m ≤ h`:
contracts `(x, y)` against `wtPM_pos(α, a) * e_m(y_a)`. -/
theorem liftOp2_opN_eval_coord {lam : ℝ} (hl : 0 < lam) {J₀ J s h k : ℕ} (hs : 2 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (τ b : ℝ) {F : (Fin (k + 2) → ℕ) → ℂ} (hF : IsHsK s F)
    {m : ℕ} (hm : m ≤ h) {zs : Fin k → ℝ} (hzs : ∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (fun n : Fin k → ℕ => liftOp2 (opN hl hJ₀ hJ τ b h) F (Fin.cons m n)) zs =
      ∑ α : Fin J₀, ∑ a : Fin J, ((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
        ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ) *
        hsKEval lam F (Fin.cons (coarseCentroid hl hJ₀ α) (Fin.cons (newCellRep hl hJ a) zs)) := by
  have h1 := contractOpN0_eval hl hs hJ₀ hJ τ b hF hzs
  -- Directly compare mode `m ≤ h` against `opN` definition using `tsum_finsetSum` as in `contractOpN0_eval`:
  have hslice_eval : ∀ (α : Fin J₀) (a : Fin J),
      hsKEval lam F (Fin.cons (coarseCentroid hl hJ₀ α) (Fin.cons (newCellRep hl hJ a) zs)) =
      ∑' n : Fin k → ℕ,
        hs2Eval lam (fun p q => F (Fin.cons p (Fin.cons q n))) (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
        ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ) := fun α a => by
    let x := coarseCentroid hl hJ₀ α
    let y := newCellRep hl hJ a
    have hx := coarseCentroid_mem hl hJ₀ α
    have hy := newCellRep_mem hl hJ a
    have hall := cons2_mem_Icc hx hy hzs
    have hsumF := (hsK_eval_le hl hs hF hall).1.norm
    let E2 := (finCons2NatEquiv k).trans (Equiv.prodComm (ℕ × ℕ) (Fin k → ℕ))
    unfold hsKEval
    rw [← Equiv.tsum_eq E2.symm]
    have hE2_symm : ∀ p : (Fin k → ℕ) × (ℕ × ℕ), E2.symm p = Fin.cons p.2.1 (Fin.cons p.2.2 p.1) := fun p => by
      apply E2.injective; rw [E2.apply_symm_apply]
      ext <;> simp [E2, finCons2NatEquiv, finConsNatEquiv]
    have hrew : ∀ p : (Fin k → ℕ) × (ℕ × ℕ),
        F (E2.symm p) * ∏ j : Fin (k + 2), ((orthoQHermite lam (E2.symm p j)
          ((Fin.cons x (Fin.cons y zs : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) j) : ℝ) : ℂ) =
        (F (Fin.cons p.2.1 (Fin.cons p.2.2 p.1)) *
          ((orthoQHermite lam p.2.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2.2 y : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ) := fun p => by
      rw [hE2_symm p, Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [mul_assoc]
    have hsumE : Summable (fun p : (Fin k → ℕ) × (ℕ × ℕ) =>
        (F (Fin.cons p.2.1 (Fin.cons p.2.2 p.1)) *
          ((orthoQHermite lam p.2.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2.2 y : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ)) :=
      Summable.of_norm ((hsumF.comp_injective E2.symm.injective).congr fun p => by rw [← hrew p]; rfl)
    rw [tsum_congr hrew]; rw [hsumE.tsum_prod]
    refine tsum_congr fun n => ?_; dsimp only; rw [tsum_mul_right]; rfl
  have hsum_term : ∀ (α : Fin J₀) (a : Fin J),
      Summable (fun n : Fin k → ℕ =>
        (((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) * ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) *
        (hs2Eval lam (fun p q => F (Fin.cons p (Fin.cons q n))) (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
          ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ))) := fun α a => by
    let x := coarseCentroid hl hJ₀ α; let y := newCellRep hl hJ a
    have hx := coarseCentroid_mem hl hJ₀ α; have hy := newCellRep_mem hl hJ a
    have hall := cons2_mem_Icc hx hy hzs
    have h1' := (hsK_eval_le hl hs hF hall).1.norm
    let E2 := (finCons2NatEquiv k).trans (Equiv.prodComm (ℕ × ℕ) (Fin k → ℕ))
    have hE2_symm : ∀ p : (Fin k → ℕ) × (ℕ × ℕ), E2.symm p = Fin.cons p.2.1 (Fin.cons p.2.2 p.1) := fun p => by
      apply E2.injective; rw [E2.apply_symm_apply]
      ext <;> simp [E2, finCons2NatEquiv, finConsNatEquiv]
    have hsumE : Summable (fun p : (Fin k → ℕ) × (ℕ × ℕ) =>
        ‖F (Fin.cons p.2.1 (Fin.cons p.2.2 p.1)) * ((orthoQHermite lam p.2.1 x : ℝ) : ℂ) * ((orthoQHermite lam p.2.2 y : ℝ) : ℂ)‖ *
        ‖∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ)‖) :=
      (h1'.comp_injective E2.symm.injective).congr fun p => by
        dsimp only [Function.comp_def, x, y]
        rw [hE2_symm p, Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [norm_mul, mul_assoc]
    have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hsumE).2
    refine Summable.of_norm ((houter.mul_left ‖(((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) * ((orthoQHermite lam m y : ℝ) : ℂ))‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul]; dsimp only; rw [tsum_mul_right]
    by_cases h0 : (∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)) = 0
    · simp [h0]
    · have hpos : 0 < ‖∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)‖ := norm_pos_iff.mpr h0
      have hslice_prod := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hsumE).1 n
      have hhs2 : Summable (fun pq : ℕ × ℕ => ‖F (Fin.cons pq.1 (Fin.cons pq.2 n)) *
          ((orthoQHermite lam pq.1 x : ℝ) : ℂ) * ((orthoQHermite lam pq.2 y : ℝ) : ℂ)‖) :=
        (hslice_prod.mul_right (‖∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)‖)⁻¹).congr fun pq => by
          dsimp only; rw [mul_inv_cancel_right₀ hpos.ne']
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hhs2) hpos.le
  simp_rw [hslice_eval, ← tsum_mul_left]
  have hsum_inner : ∀ α : Fin J₀,
      (∑ a : Fin J, ∑' n : Fin k → ℕ,
        (((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) * ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) *
        (hs2Eval lam (fun p q => F (Fin.cons p (Fin.cons q n))) (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
          ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ))) =
      ∑' n : Fin k → ℕ, ∑ a : Fin J,
        (((wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) * ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) *
        (hs2Eval lam (fun p q => F (Fin.cons p (Fin.cons q n))) (coarseCentroid hl hJ₀ α) (newCellRep hl hJ a) *
          ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)) := fun α =>
    (Summable.tsum_finsetSum fun a _ => hsum_term α a).symm
  simp_rw [hsum_inner]
  rw [← Summable.tsum_finsetSum fun α _ => summable_sum fun a _ => hsum_term α a]
  unfold hsKEval liftOp2 opN
  refine tsum_congr fun n => ?_
  simp only [Fin.cons_zero, Fin.cons_succ, hm, ↓reduceIte]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring

/-- Exact evaluation of `liftOp1 (opM hl hJ₀ hJ τ b h α)` at coordinate `m ≤ h`. -/
theorem liftOp1_opM_eval_coord {lam : ℝ} (hl : 0 < lam) {J₀ J s h k : ℕ} (hs : 2 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (τ b : ℝ) (α : Fin J₀) {F : (Fin (k + 1) → ℕ) → ℂ} (hF : IsHsK s F)
    {m : ℕ} (hm : m ≤ h) {zs : Fin k → ℝ} (hzs : ∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    hsKEval lam (fun n : Fin k → ℕ => liftOp1 (opM hl hJ₀ hJ τ b h α) F (Fin.cons m n)) zs =
      ∑ a : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) *
        ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ) *
        hsKEval lam F (Fin.cons (newCellRep hl hJ a) zs) := by
  have hslice_eval : ∀ a : Fin J,
      hsKEval lam F (Fin.cons (newCellRep hl hJ a) zs) =
      ∑' n : Fin k → ℕ,
        hs1Eval lam (fun p => F (Fin.cons p n)) (newCellRep hl hJ a) *
        ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ) := fun a => by
    let y := newCellRep hl hJ a; have hy := newCellRep_mem hl hJ a
    have hall := cons1_mem_Icc hy hzs
    have hsumF := (hsK_eval_le hl hs hF hall).1.norm
    let E1 := (finConsNatEquiv k).trans (Equiv.prodComm ℕ (Fin k → ℕ))
    unfold hsKEval; rw [← Equiv.tsum_eq E1.symm]
    have hE1_symm : ∀ p : (Fin k → ℕ) × ℕ, E1.symm p = Fin.cons p.2 p.1 := fun p => by
      apply E1.injective; rw [E1.apply_symm_apply]
      ext <;> simp [E1, finConsNatEquiv]
    have hrew : ∀ p : (Fin k → ℕ) × ℕ,
        F (E1.symm p) * ∏ j : Fin (k + 1), ((orthoQHermite lam (E1.symm p j)
          ((Fin.cons y zs : Fin (k + 1) → ℝ) j) : ℝ) : ℂ) =
        (F (Fin.cons p.2 p.1) * ((orthoQHermite lam p.2 y : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ) := fun p => by
      rw [hE1_symm p, Fin.prod_univ_succ]; simp [mul_assoc]
    have hsumE : Summable (fun p : (Fin k → ℕ) × ℕ =>
        (F (Fin.cons p.2 p.1) * ((orthoQHermite lam p.2 y : ℝ) : ℂ)) *
        ∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ)) :=
      Summable.of_norm ((hsumF.comp_injective E1.symm.injective).congr fun p => by rw [← hrew p]; rfl)
    rw [tsum_congr hrew]; rw [hsumE.tsum_prod]
    refine tsum_congr fun n => ?_; dsimp only; rw [tsum_mul_right]; rfl
  have hsum_term : ∀ a : Fin J,
      Summable (fun n : Fin k → ℕ =>
        ((((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) * ((orthoQHermite lam m (newCellRep hl hJ a) : ℝ) : ℂ)) *
        (hs1Eval lam (fun p => F (Fin.cons p n)) (newCellRep hl hJ a) *
          ∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ))) := fun a => by
    let y := newCellRep hl hJ a; have hy := newCellRep_mem hl hJ a
    have hall := cons1_mem_Icc hy hzs
    have h1 := (hsK_eval_le hl hs hF hall).1.norm
    let E1 := (finConsNatEquiv k).trans (Equiv.prodComm ℕ (Fin k → ℕ))
    have hE1_symm : ∀ p : (Fin k → ℕ) × ℕ, E1.symm p = Fin.cons p.2 p.1 := fun p => by
      apply E1.injective; rw [E1.apply_symm_apply]
      ext <;> simp [E1, finConsNatEquiv]
    have hsumE : Summable (fun p : (Fin k → ℕ) × ℕ =>
        ‖F (Fin.cons p.2 p.1) * ((orthoQHermite lam p.2 y : ℝ) : ℂ)‖ *
        ‖∏ j : Fin k, ((orthoQHermite lam (p.1 j) (zs j) : ℝ) : ℂ)‖) :=
      (h1.comp_injective E1.symm.injective).congr fun p => by
        dsimp only [Function.comp_def, y]
        rw [hE1_symm p, Fin.prod_univ_succ]; simp [norm_mul, mul_assoc]
    have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hsumE).2
    refine Summable.of_norm ((houter.mul_left ‖((((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (α, a) : ℝ) : ℂ) * ((orthoQHermite lam m y : ℝ) : ℂ))‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul]; dsimp only; rw [tsum_mul_right]
    by_cases h0 : (∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)) = 0
    · simp [h0]
    · have hpos : 0 < ‖∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)‖ := norm_pos_iff.mpr h0
      have hslice_prod := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hsumE).1 n
      have hhs1 : Summable (fun p : ℕ => ‖F (Fin.cons p n) * ((orthoQHermite lam p y : ℝ) : ℂ)‖) :=
        (hslice_prod.mul_right (‖∏ j : Fin k, ((orthoQHermite lam (n j) (zs j) : ℝ) : ℂ)‖)⁻¹).congr fun p => by
          dsimp only; rw [mul_inv_cancel_right₀ hpos.ne']
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hhs1) hpos.le
  simp_rw [hslice_eval, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun a _ => hsum_term a]
  unfold hsKEval liftOp1 opM
  refine tsum_congr fun n => ?_
  simp only [Fin.cons_zero, Fin.cons_succ, hm, ↓reduceIte]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring

theorem hsKJet2ToHead4_c2_hsNorm_le (s h : ℕ) {F : HsKJet2 4} (hF : IsHsKJet2 s F) :
    hsNorm s (fun idx : HeadIdx4 h => F.c2 idx.val) ≤ hsKJet2Norm s F := by
  have h1 := hsKToHead4_hsNorm_le s h hF.2.2
  unfold hsKJet2Norm; linarith [hsKNorm_nonneg s F.c0, hsKNorm_nonneg s F.c1]

end HsKJet2Algebra

/-! ### Section 3: Value-Level Flat Model (`modelFourCycleFlat`) and Exact Opposite-Cut Cancellation -/

section OppositeCutCancel

private theorem outerIdx_eq_orderEmbOfFin {k : ℕ} (V : Finset (Fin k)) :
    outerIdx V = ⇑(V.orderEmbOfFin rfl) :=
  (Finset.orderEmbOfFin_unique rfl (outerIdx_mem V) (outerIdx_strictMono V)).symm

private theorem outerIdx_surj {k : ℕ} (V : Finset (Fin k)) {y : Fin k} (hy : y ∈ V) :
    ∃ r : Fin V.card, outerIdx V r = y := by
  rw [outerIdx_eq_orderEmbOfFin]
  exact Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin]; exact hy)

private theorem orderEmbOfFin_cast {k a b : ℕ} (V : Finset (Fin k))
    (ha : V.card = a) (hb : V.card = b) (hab : a = b) (x : Fin a) :
    V.orderEmbOfFin ha x = V.orderEmbOfFin hb (x.cast hab) := by
  subst hab; rfl

/-- Predicate-restricted flat-`κ₂` geodesic word mean over `T : RootedCactus (k + 1)`. -/
def geodesicWordMeanFlatProbPred {k J₀ J : ℕ} (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (P : RootedCactus (k + 1) → Prop) (xs : Fin (k + 1) → Fin J₀ × Fin J) : ℂ :=
  ∑ T : RootedCactus (k + 1),
    if P T then
      cumulantProdFlat J₀ m T (fun i => (xs i).1) *
      ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
    else 0

/-- Full flat-`κ₂` geodesic word mean over `T : RootedCactus (k + 1)`. -/
def geodesicWordMeanFlatProb {k J₀ J : ℕ} (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (xs : Fin (k + 1) → Fin J₀ × Fin J) : ℂ :=
  geodesicWordMeanFlatProbPred p m (fun _ => True) xs

/-- Equivalence relation `SameKreweras T i j`: `i` and `j` lie in the same Kreweras block of `T`. -/
def SameKreweras {k : ℕ} (T : RootedCactus (k + 1)) (i j : Fin (k + 1)) : Prop :=
  ∃ B ∈ krewerasBlocks T, i ∈ B ∧ j ∈ B

theorem SameKreweras.refl {k : ℕ} (T : RootedCactus (k + 1)) (i : Fin (k + 1)) :
    SameKreweras T i i := by
  obtain ⟨B, hB, hiB⟩ := (krewerasBlocksCore_spec T).2.2.2.1 i
  exact ⟨B, hB, hiB, hiB⟩

theorem SameKreweras.symm {k : ℕ} {T : RootedCactus (k + 1)} {i j : Fin (k + 1)}
    (h : SameKreweras T i j) : SameKreweras T j i :=
  let ⟨B, hB, hi, hj⟩ := h; ⟨B, hB, hj, hi⟩

theorem SameKreweras.trans {k : ℕ} {T : RootedCactus (k + 1)} {i j l : Fin (k + 1)}
    (h1 : SameKreweras T i j) (h2 : SameKreweras T j l) : SameKreweras T i l := by
  obtain ⟨B₁, hB₁, hi₁, hj₁⟩ := h1
  obtain ⟨B₂, hB₂, hj₂, hl₂⟩ := h2
  have hpw := (krewerasBlocksCore_spec T).2.2.1
  have hEq : B₁ = B₂ := by
    by_contra hne
    have hdisj : Disjoint B₁ B₂ := by
      have : ∀ (L : List (Finset (Fin (k + 1)))), L.Pairwise Disjoint →
          ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := fun L => by
        induction L with
        | nil => intro _ _ h; exact (List.not_mem_nil h).elim
        | cons x xs ih =>
          intro hp A hA B hB hAB
          rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
          rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
          · exact (hAB rfl).elim
          · exact hx B hB'
          · exact (hx A hA').symm
          · exact ih hxs A hA' B hB' hAB
      exact this _ hpw B₁ hB₁ B₂ hB₂ hne
    exact Finset.disjoint_left.mp hdisj hj₁ hj₂
  exact ⟨B₁, hB₁, hi₁, hEq ▸ hl₂⟩

theorem krewerasWeight_prod_eq_zero_of_same_ne {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (T : RootedCactus (k + 1)) (xs : Fin (k + 1) → C) {i j : Fin (k + 1)}
    (hsame : SameKreweras T i j) (hne : xs i ≠ xs j) :
    ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod = 0 := by
  obtain ⟨B, hB, hiB, hjB⟩ := hsame
  refine List.prod_eq_zero (List.mem_map.mpr ⟨B, hB, ?_⟩)
  rw [krewerasBlockWeight_const_eq p xs i hiB, if_neg]
  intro hall; exact hne (hall j hjB).symm

theorem krewerasWeight_prod_eq_zero_of_p_zero {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (T : RootedCactus (k + 1)) (xs : Fin (k + 1) → C) {i : Fin (k + 1)} (hp0 : p (xs i) = 0) :
    ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod = 0 := by
  obtain ⟨B, hB, hiB⟩ := (krewerasBlocksCore_spec T).2.2.2.1 i
  refine List.prod_eq_zero (List.mem_map.mpr ⟨B, hB, ?_⟩)
  rw [krewerasBlockWeight_const_eq p xs i hiB]; split_ifs <;> simp [hp0]

/-- `n`-fold cyclic rotation on `Fin (k + 1)` and `RootedCactus (k + 1)`. -/
def finRotPow (k n : ℕ) : Equiv.Perm (Fin (k + 1)) := (finRot1 k) ^ n
def rotCactusPow (k n : ℕ) : RootedCactus (k + 1) ≃ RootedCactus (k + 1) := (rotCactus k) ^ n

theorem finRotPow_val (k n : ℕ) (x : Fin (k + 1)) :
    (finRotPow k n x).val = (x.val + n) % (k + 1) := by
  induction n with
  | zero => simp [finRotPow, Nat.mod_eq_of_lt x.isLt]
  | succ m ih =>
    have hstep : finRotPow k (m + 1) x = finRot1 k (finRotPow k m x) := by
      unfold finRotPow; rw [pow_succ']; rfl
    rw [hstep]
    change ((finRotPow k m x) + (1 : Fin (k + 1))).val = (x.val + (m + 1)) % (k + 1)
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.mod_one]
    · have h1 : (1 : Fin (k + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < k + 1 by omega)
      rw [Fin.val_add, h1, ih, Nat.mod_add_mod, add_assoc]

theorem cumulantProdFlat_rotCactusPow {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    {k : ℕ} (n : ℕ) (T : RootedCactus (k + 1)) (αs : Fin (k + 1) → Fin J₀) :
    cumulantProdFlat J₀ m (rotCactusPow k n T) αs =
      cumulantProdFlat J₀ m T (fun i => αs (finRotPow k n i)) := by
  induction n generalizing T αs with
  | zero => rfl
  | succ r ih =>
    have hrot : rotCactusPow k (r + 1) T = rotCactus k (rotCactusPow k r T) := by
      unfold rotCactusPow; rw [pow_succ']; rfl
    rw [hrot, cumulantProdFlat_rotCactus hJ₀ m hm_cyc, ih]
    congr 1; funext i; unfold finRotPow; rw [pow_succ']; rfl

theorem krewerasWeight_prod_rotCactusPow {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (n : ℕ) (T : RootedCactus (k + 1)) (xs : Fin (k + 1) → C) :
    ((krewerasBlocks (rotCactusPow k n T)).map fun B => krewerasBlockWeight p xs B).prod =
      ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fun i => xs (finRotPow k n i)) B).prod := by
  induction n generalizing T xs with
  | zero => rfl
  | succ r ih =>
    have hrot : rotCactusPow k (r + 1) T = rotCactus k (rotCactusPow k r T) := by
      unfold rotCactusPow; rw [pow_succ']; rfl
    rw [hrot, krewerasWeight_prod_rotCactus, ih]
    congr 1; refine List.map_congr_left fun B _ => ?_
    congr 1; funext i; unfold finRotPow; rw [pow_succ']; rfl

theorem sameKreweras_rotCactusPow_iff {k : ℕ} (n : ℕ) (T : RootedCactus (k + 1)) (i j : Fin (k + 1)) :
    SameKreweras (rotCactusPow k n T) (finRotPow k n i) (finRotPow k n j) ↔ SameKreweras T i j := by
  induction n with
  | zero => rfl
  | succ r ih =>
    have hrot : rotCactusPow k (r + 1) T = rotCactus k (rotCactusPow k r T) := by
      unfold rotCactusPow; rw [pow_succ']; rfl
    have hfi : finRotPow k (r + 1) i = finRot1 k (finRotPow k r i) := by
      unfold finRotPow; rw [pow_succ']; rfl
    have hfj : finRotPow k (r + 1) j = finRot1 k (finRotPow k r j) := by
      unfold finRotPow; rw [pow_succ']; rfl
    rw [hrot, hfi, hfj]
    exact (kreweras_same_rotCactus_iff (rotCactusPow k r T) (finRotPow k r i) (finRotPow k r j)).trans ih

/-- Anti-cyclic involution `φ(x) = Fin.rev (finRot1 k x)` on `Fin (k + 1)` (`x < k ↦ k - 1 - x`, `k ↦ k`),
preserving noncrossingness while mapping Kreweras blocks by `Fin.rev`. -/
private def revFlipPerm (k : ℕ) : Equiv.Perm (Fin (k + 1)) :=
  (finRot1 k).trans (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩)

private theorem finRot1_val_ite (k : ℕ) (x : Fin (k + 1)) :
    (finRot1 k x).val = if x.val = k then 0 else x.val + 1 := by
  change (x + (1 : Fin (k + 1))).val = _
  by_cases hk0 : k = 0
  · subst hk0; have hx : x.val = 0 := Nat.lt_one_iff.mp x.isLt; simp
  · have h1 : (1 : Fin (k + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < k + 1 by omega)
    rw [Fin.val_add, h1]; split_ifs with hxk
    · rw [hxk, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

private theorem revFlipPerm_cases (k : ℕ) (x : Fin (k + 1)) :
    (x.val < k → (revFlipPerm k x).val = k - 1 - x.val) ∧
    (x.val = k → (revFlipPerm k x).val = k) := by
  have happ : revFlipPerm k x = Fin.rev (finRot1 k x) := rfl
  simp only [happ, Fin.val_rev, finRot1_val_ite]
  constructor
  · intro hlt; rw [if_neg (by omega)]; omega
  · intro heq; rw [if_pos heq]; omega

private theorem revFlipPerm_invol (k : ℕ) (x : Fin (k + 1)) :
    revFlipPerm k (revFlipPerm k x) = x := by
  apply Fin.ext
  by_cases hx : x.val = k
  · have h1 := (revFlipPerm_cases k x).2 hx
    have h2 := (revFlipPerm_cases k (revFlipPerm k x)).2 h1
    omega
  · have hxlt : x.val < k := by have := x.isLt; omega
    have h1 := (revFlipPerm_cases k x).1 hxlt
    have h2 := (revFlipPerm_cases k (revFlipPerm k x)).1 (by omega)
    omega

private theorem revFlipPerm_rev_eq (k : ℕ) (x : Fin (k + 1)) :
    Fin.rev (revFlipPerm k x) = finRot1 k x := by
  change Fin.rev (Fin.rev (finRot1 k x)) = finRot1 k x
  exact Fin.rev_rev _

private def revFlipNCP (k : ℕ) (P : NoncrossingPartition (k + 1)) : NoncrossingPartition (k + 1) where
  blocks := P.blocks.image (Finset.image (revFlipPerm k))
  nonempty := fun A hA => by obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA; exact (P.nonempty B hB).image _
  disjoint := fun A₁ hA₁ A₂ hA₂ hne => by
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hA₂
    have hneB : B₁ ≠ B₂ := fun h => hne (by rw [h])
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hx₂
      exact Finset.disjoint_left.mp (P.disjoint hB₁ hB₂ hneB) hy₁ (((revFlipPerm k).injective heq) ▸ hy₂)
  cover := fun i => by
    obtain ⟨B, hB, hiB⟩ := P.cover (revFlipPerm k i)
    exact ⟨B.image (revFlipPerm k), Finset.mem_image.mpr ⟨B, hB, rfl⟩,
      Finset.mem_image.mpr ⟨revFlipPerm k i, hiB, revFlipPerm_invol k i⟩⟩
  noncrossing := fun A hA B hB hne a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ⟨h1, h2, h3⟩ => by
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
    have hne0 : A₀ ≠ B₀ := fun h => hne (by rw [h])
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp ha₂
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb₂
    have h1v : (revFlipPerm k x₁).val < (revFlipPerm k y₁).val := h1
    have h2v : (revFlipPerm k y₁).val < (revFlipPerm k x₂).val := h2
    have h3v : (revFlipPerm k x₂).val < (revFlipPerm k y₂).val := h3
    have hx₁lt : x₁.val < k := by by_contra hge; have := (revFlipPerm_cases k x₁).2 (by have := x₁.isLt; omega); have := (revFlipPerm k y₂).isLt; omega
    have hy₁lt : y₁.val < k := by by_contra hge; have := (revFlipPerm_cases k y₁).2 (by have := y₁.isLt; omega); have := (revFlipPerm k y₂).isLt; omega
    have hx₂lt : x₂.val < k := by by_contra hge; have := (revFlipPerm_cases k x₂).2 (by have := x₂.isLt; omega); have := (revFlipPerm k y₂).isLt; omega
    have hfx1 := (revFlipPerm_cases k x₁).1 hx₁lt
    have hfy1 := (revFlipPerm_cases k y₁).1 hy₁lt
    have hfx2 := (revFlipPerm_cases k x₂).1 hx₂lt
    by_cases hy₂lt : y₂.val < k
    · have hfy2 := (revFlipPerm_cases k y₂).1 hy₂lt
      exact P.noncrossing B₀ hB₀ A₀ hA₀ hne0.symm y₂ hy₂ y₁ hy₁ x₂ hx₂ x₁ hx₁
        ⟨by change y₂.val < x₂.val; omega, by change x₂.val < y₁.val; omega, by change y₁.val < x₁.val; omega⟩
    · have hy₂eq : y₂.val = k := by have := y₂.isLt; omega
      exact P.noncrossing A₀ hA₀ B₀ hB₀ hne0 x₂ hx₂ x₁ hx₁ y₁ hy₁ y₂ hy₂
        ⟨by change x₂.val < y₁.val; omega, by change y₁.val < x₁.val; omega, by change x₁.val < y₂.val; omega⟩

private theorem revFlipNCP_invol (k : ℕ) : Function.Involutive (revFlipNCP k) := fun P => by
  ext A; simp only [revFlipNCP, Finset.mem_image]
  constructor
  · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
    have heq : (C.image (revFlipPerm k)).image (revFlipPerm k) = C := by
      ext x; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by rw [revFlipPerm_invol] at h; exact h ▸ hz,
        fun hx => ⟨revFlipPerm k x, ⟨x, hx, rfl⟩, revFlipPerm_invol k x⟩⟩
    rw [heq]; exact hC
  · intro hA
    refine ⟨A.image (revFlipPerm k), ⟨A, hA, rfl⟩, ?_⟩
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ => by rw [revFlipPerm_invol] at h; exact h ▸ hz,
      fun hx => ⟨revFlipPerm k x, ⟨x, hx, rfl⟩, revFlipPerm_invol k x⟩⟩

/-- Exact reversal involution on `RootedCactus (k + 1)` induced by `revFlipPerm k`. -/
private def revFlipCactus (k : ℕ) : RootedCactus (k + 1) ≃ RootedCactus (k + 1) :=
  (cactusToNCP (k + 1)).trans (((revFlipNCP_invol k).toPerm (revFlipNCP k)).trans (cactusToNCP (k + 1)).symm)

private theorem cactusBlockSet_revFlipCactus (k : ℕ) (T : RootedCactus (k + 1)) :
    cactusBlockSet (revFlipCactus k T) = (cactusBlockSet T).image (Finset.image (revFlipPerm k)) :=
  congrArg NoncrossingPartition.blocks
    ((cactusToNCP (k + 1)).apply_symm_apply (revFlipNCP k (cactusToNCP (k + 1) T)))

private theorem zero_mem_rightSpineSet_loc {k : ℕ} (T : RootedCactus (k + 1)) :
    (0 : Fin (k + 1)) ∈ rightSpineSet T := by
  cases T; simp only [rightSpineSet]; split_ifs <;> simp

private theorem sameKreweras_revFlipCactus_iff {k : ℕ} (T : RootedCactus (k + 1)) (i j : Fin (k + 1)) :
    SameKreweras (revFlipCactus k T) (Fin.rev i) (Fin.rev j) ↔ SameKreweras T i j := by
  by_cases hij : i = j
  · subst hij; exact ⟨fun _ => SameKreweras.refl T i, fun _ => SameKreweras.refl _ _⟩
  · wlog hlt : i < j generalizing i j
    · exact ⟨fun h => (this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))).mp h.symm |>.symm,
        fun h => (this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))).mpr h.symm |>.symm⟩
    have hlt_rev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hlt
    change (∃ B ∈ krewerasBlocks (revFlipCactus k T), Fin.rev i ∈ B ∧ Fin.rev j ∈ B) ↔
      ∃ B ∈ krewerasBlocks T, i ∈ B ∧ j ∈ B
    simp_rw [and_comm (a := Fin.rev i ∈ _)]
    rw [kreweras_same_iff_no_straddle (revFlipCactus k T) (Fin.rev j) (Fin.rev i) hlt_rev,
      kreweras_same_iff_no_straddle T i j hlt, cactusBlockSet_revFlipCactus]
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun A _ => ?_
    have hmem_iff : ∀ z : Fin (k + 1),
        (Fin.rev j ≤ revFlipPerm k z ∧ revFlipPerm k z < Fin.rev i) ↔ (i ≤ z ∧ z < j) := fun z => by
      have hi_lt : i.val < k := by have := j.isLt; have : i.val < j.val := hlt; omega
      by_cases hz : z.val < k
      · have hfz := (revFlipPerm_cases k z).1 hz
        simp only [Fin.le_def, Fin.lt_def, Fin.val_rev, hfz]; omega
      · have hzeq : z.val = k := by have := z.isLt; omega
        have hfz := (revFlipPerm_cases k z).2 hzeq
        simp only [Fin.le_def, Fin.lt_def, Fin.val_rev, hfz]; have := j.isLt; omega
    have hnot_iff : ∀ z : Fin (k + 1),
        (revFlipPerm k z < Fin.rev j ∨ Fin.rev i ≤ revFlipPerm k z) ↔ (z < i ∨ j ≤ z) := fun z => by
      have hL : (revFlipPerm k z < Fin.rev j ∨ Fin.rev i ≤ revFlipPerm k z) ↔
          ¬ (Fin.rev j ≤ revFlipPerm k z ∧ revFlipPerm k z < Fin.rev i) :=
        ⟨fun h ⟨h1', h2'⟩ => h.elim (not_lt_of_ge h1') (not_lt_of_ge · h2'),
         fun hn => if h1' : Fin.rev j ≤ revFlipPerm k z then Or.inr (not_lt.mp fun h2' => hn ⟨h1', h2'⟩)
                   else Or.inl (not_le.mp h1')⟩
      have hR : (z < i ∨ j ≤ z) ↔ ¬ (i ≤ z ∧ z < j) :=
        ⟨fun h ⟨h1', h2'⟩ => h.elim (not_lt_of_ge h1') (not_lt_of_ge · h2'),
         fun hn => if h1' : i ≤ z then Or.inr (not_lt.mp fun h2' => hn ⟨h1', h2'⟩) else Or.inl (not_le.mp h1')⟩
      rw [hL, hR, hmem_iff z]
    exact or_congr (forall₂_congr fun z _ => hmem_iff z) (forall₂_congr fun z _ => hnot_iff z)

private theorem krewerasBlocks_nodup {k : ℕ} (T : RootedCactus (k + 1)) :
    (krewerasBlocks T).Nodup :=
  (krewerasBlocksCore_spec T).2.2.1.imp_of_mem fun {A B} hA _ hdj hEq => by
    subst hEq
    have hne : A.Nonempty := by
      rcases List.mem_append.mp hA with hc | hr
      · exact (krewerasBlocksCore_spec T).1 A hc
      · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet_loc _⟩
    obtain ⟨x, hx⟩ := hne; exact Finset.disjoint_left.mp hdj hx hx

private theorem krewerasBlocks_toFinset_revFlipCactus {k : ℕ} (T : RootedCactus (k + 1)) :
    (krewerasBlocks (revFlipCactus k T)).toFinset = (krewerasBlocks T).toFinset.image (Finset.image Fin.rev) := by
  have hspec := krewerasBlocksCore_spec T
  have hspecR := krewerasBlocksCore_spec (revFlipCactus k T)
  have huniq : ∀ (T' : RootedCactus (k + 1)) {B₁ B₂ : Finset (Fin (k + 1))},
      B₁ ∈ krewerasBlocks T' → B₂ ∈ krewerasBlocks T' → ∀ x, x ∈ B₁ → x ∈ B₂ → B₁ = B₂ := by
    intro T' B₁ B₂ h1 h2 x hx1 hx2
    by_contra hne
    have hpw := List.pairwise_iff_getElem.mp (krewerasBlocksCore_spec T').2.2.1
    obtain ⟨p', hp', rfl⟩ := List.getElem_of_mem h1
    obtain ⟨q', hq', hq_eq⟩ := List.getElem_of_mem h2
    have hdj : Disjoint ((krewerasBlocks T')[p']'hp') ((krewerasBlocks T')[q']'hq') := by
      rcases lt_or_gt_of_ne (fun heq : p' = q' => hne (by subst heq; exact hq_eq)) with hlt | hlt
      · exact hpw p' q' hp' hq' hlt
      · exact (hpw q' p' hq' hp' hlt).symm
    exact Finset.disjoint_left.mp hdj hx1 (hq_eq.symm ▸ hx2)
  ext B; simp only [List.mem_toFinset, Finset.mem_image]
  constructor
  · intro hB
    have hneB : B.Nonempty := by
      rcases List.mem_append.mp hB with hc | hr
      · exact hspecR.1 B hc
      · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet_loc _⟩
    obtain ⟨x, hx⟩ := hneB
    obtain ⟨B₀, hB₀, hx₀⟩ := hspec.2.2.2.1 (Fin.rev x)
    refine ⟨B₀, hB₀, ?_⟩
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨B', hB', h1', h2'⟩ := (sameKreweras_revFlipCactus_iff T (Fin.rev x) z).mpr ⟨B₀, hB₀, hx₀, hz⟩
      rw [Fin.rev_rev] at h1'
      exact (huniq (revFlipCactus k T) hB' hB x h1' hx) ▸ h2'
    · intro hy
      obtain ⟨B', hB', h1', h2'⟩ := (sameKreweras_revFlipCactus_iff T (Fin.rev x) (Fin.rev y)).mp
        ⟨B, hB, by rwa [Fin.rev_rev], by rwa [Fin.rev_rev]⟩
      exact ⟨Fin.rev y, (huniq T hB' hB₀ (Fin.rev x) h1' hx₀) ▸ h2', Fin.rev_rev y⟩
  · rintro ⟨B₀, hB₀, rfl⟩
    have hneB₀ : B₀.Nonempty := by
      rcases List.mem_append.mp hB₀ with hc | hr
      · exact hspec.1 B₀ hc
      · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet_loc _⟩
    obtain ⟨x, hx⟩ := hneB₀
    obtain ⟨B, hB, hxB⟩ := hspecR.2.2.2.1 (Fin.rev x)
    have hBeq : B = B₀.image Fin.rev := by
      ext y; simp only [Finset.mem_image]
      constructor
      · intro hy
        obtain ⟨B', hB', h1', h2'⟩ := (sameKreweras_revFlipCactus_iff T x (Fin.rev y)).mp
          ⟨B, hB, hxB, by rwa [Fin.rev_rev]⟩
        exact ⟨Fin.rev y, (huniq T hB' hB₀ x h1' hx) ▸ h2', Fin.rev_rev y⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨B', hB', h1', h2'⟩ := (sameKreweras_revFlipCactus_iff T x z).mpr ⟨B₀, hB₀, hx, hz⟩
        exact (huniq (revFlipCactus k T) hB' hB (Fin.rev x) h1' hxB) ▸ h2'
    exact hBeq ▸ hB

private theorem cumulantDegSum_revFlipCactus {k : ℕ} (T : RootedCactus (k + 1)) :
    cumulantDegSum (revFlipCactus k T) = cumulantDegSum T := by
  have h1 := krewerasCount_eq_cumulantDegSum_add_one (Nat.succ_pos k) T
  have h2 := krewerasCount_eq_cumulantDegSum_add_one (Nat.succ_pos k) (revFlipCactus k T)
  have hl1 : (krewerasBlocks T).length = krewerasCount T := by
    unfold krewerasBlocks; simp [(krewerasBlocksCore_spec T).2.1]
  have hl2 : (krewerasBlocks (revFlipCactus k T)).length = krewerasCount (revFlipCactus k T) := by
    unfold krewerasBlocks; simp [(krewerasBlocksCore_spec (revFlipCactus k T)).2.1]
  have hcard : (krewerasBlocks (revFlipCactus k T)).length = (krewerasBlocks T).length := by
    rw [← List.toFinset_card_of_nodup (krewerasBlocks_nodup (revFlipCactus k T)),
      ← List.toFinset_card_of_nodup (krewerasBlocks_nodup T),
      krewerasBlocks_toFinset_revFlipCactus,
      Finset.card_image_of_injective _ (Finset.image_injective Fin.rev_injective)]
  omega

private theorem krewerasWeight_prod_revFlipCactus {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (T : RootedCactus (k + 1)) (xs : Fin (k + 1) → C) :
    ((krewerasBlocks (revFlipCactus k T)).map fun B => krewerasBlockWeight p (fun i => xs (Fin.rev i)) B).prod =
      star (((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod) := by
  rw [← List.prod_toFinset _ (krewerasBlocks_nodup (revFlipCactus k T)),
    ← List.prod_toFinset _ (krewerasBlocks_nodup T),
    krewerasBlocks_toFinset_revFlipCactus,
    Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective Fin.rev_injective h), star_prod]
  refine Finset.prod_congr rfl fun B hB => ?_
  have hneB : B.Nonempty := by
    rcases List.mem_append.mp (List.mem_toFinset.mp hB) with hc | hr
    · exact (krewerasBlocksCore_spec T).1 B hc
    · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet_loc _⟩
  obtain ⟨i₀, hi₀⟩ := hneB
  rw [krewerasBlockWeight_const_eq p (fun i => xs (Fin.rev i)) (Fin.rev i₀) (Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩),
    krewerasBlockWeight_const_eq p xs i₀ hi₀, Fin.rev_rev]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Fin.rev_rev]
  split_ifs <;> simp

/-- Key block-endpoint lemma: for any block `A ∈ cactusBlockSet T` and `j : Fin A.card`,
`finRot1 k (outerIdx A j)` and `outerIdx A (j + 1 mod A.card)` share a Kreweras block of `T`. -/
private theorem sameKreweras_block_next {k : ℕ} (T : RootedCactus (k + 1)) {A : Finset (Fin (k + 1))}
    (hA : A ∈ cactusBlockSet T) (j : Fin A.card) :
    let hpos : 0 < A.card := Finset.card_pos.mpr ((cactusToNCPFun T).nonempty A hA)
    let j' : Fin A.card := ⟨(j.val + 1) % A.card, Nat.mod_lt _ hpos⟩
    SameKreweras T (finRot1 k (outerIdx A j)) (outerIdx A j') := by
  intro hpos j'
  let x := outerIdx A j
  let x' := outerIdx A j'
  by_cases heq : finRot1 k x = x'
  · rw [heq]; exact SameKreweras.refl T x'
  · by_cases hwrap : j.val + 1 < A.card
    · have hj' : j'.val = j.val + 1 := Nat.mod_eq_of_lt hwrap
      have hxx' : x < x' := (outerIdx_strictMono A) (by change j.val < j'.val; omega)
      have hxk : x.val < k := by have := x'.isLt; have : x.val < x'.val := hxx'; omega
      have hrx : (finRot1 k x).val = x.val + 1 := by rw [finRot1_val_ite, if_neg (by omega)]
      have hlt : finRot1 k x < x' := by
        change (finRot1 k x).val < x'.val
        have hne' : (finRot1 k x).val ≠ x'.val := fun h => heq (Fin.ext h)
        have : x.val < x'.val := hxx'; omega
      change ∃ B ∈ krewerasBlocks T, finRot1 k x ∈ B ∧ x' ∈ B
      rw [kreweras_same_iff_no_straddle T (finRot1 k x) x' hlt]
      intro B hB
      by_cases hBA : B = A
      · rw [hBA]; right; intro y hy
        obtain ⟨r, hr_eq⟩ := outerIdx_surj A hy
        by_cases hrj : r ≤ j
        · left; have h1 : y ≤ x := hr_eq ▸ (outerIdx_strictMono A).monotone hrj
          change y.val < (finRot1 k x).val; have : y.val ≤ x.val := h1; omega
        · right; have hrj' : j' ≤ r := by change j'.val ≤ r.val; have : j.val < r.val := not_le.mp hrj; omega
          exact hr_eq ▸ (outerIdx_strictMono A).monotone hrj'
      · by_cases hsome : ∃ y ∈ B, finRot1 k x ≤ y ∧ y < x'
        · left; obtain ⟨y₀, hy₀, h1, h2⟩ := hsome
          intro y hy; by_contra hn
          have hxy0 : x < y₀ := by change x.val < y₀.val; have : (finRot1 k x).val ≤ y₀.val := h1; omega
          by_cases hyl : y < finRot1 k x
          · have hy_lt_x : y < x := by
              have hne_x : y ≠ x := fun h => Finset.disjoint_left.mp ((cactusToNCPFun T).disjoint hB hA hBA) hy (h ▸ outerIdx_mem A j)
              change y.val < x.val; have : y.val < (finRot1 k x).val := hyl; have : y.val ≠ x.val := fun h => hne_x (Fin.ext h); omega
            exact (cactusToNCPFun T).noncrossing B hB A hA hBA y hy y₀ hy₀ x (outerIdx_mem A j) x' (outerIdx_mem A j') ⟨hy_lt_x, hxy0, h2⟩
          · have hy_ge : x' ≤ y := not_lt.mp fun hlt' => hn ⟨not_lt.mp hyl, hlt'⟩
            have hy_gt : x' < y := lt_of_le_of_ne hy_ge fun h =>
              Finset.disjoint_left.mp ((cactusToNCPFun T).disjoint hA hB (Ne.symm hBA)) (outerIdx_mem A j') (by rw [← h] at hy; exact hy)
            exact (cactusToNCPFun T).noncrossing A hA B hB (Ne.symm hBA) x (outerIdx_mem A j) x' (outerIdx_mem A j') y₀ hy₀ y hy ⟨hxy0, h2, hy_gt⟩
        · right; intro y hy
          by_cases h1 : y < finRot1 k x
          · exact Or.inl h1
          · right; exact not_lt.mp fun h2 => hsome ⟨y, hy, not_lt.mp h1, h2⟩
    · have hj_last : j.val + 1 = A.card := by have := j.isLt; omega
      have hj' : j'.val = 0 := by simp [j', hj_last]
      have hx_ge : ∀ y ∈ A, y ≤ x := fun y hy => by
        obtain ⟨r, hr⟩ := outerIdx_surj A hy
        exact hr ▸ (outerIdx_strictMono A).monotone (by change r.val ≤ j.val; have := r.isLt; omega)
      have hx'_le : ∀ y ∈ A, x' ≤ y := fun y hy => by
        obtain ⟨r, hr⟩ := outerIdx_surj A hy
        exact hr ▸ (outerIdx_strictMono A).monotone (by change j'.val ≤ r.val; omega)
      by_cases hxk : x.val = k
      · have hrx0 : finRot1 k x = 0 := Fin.ext (by rw [finRot1_val_ite, if_pos hxk]; rfl)
        rw [hrx0] at heq ⊢
        have hlt : (0 : Fin (k + 1)) < x' := Fin.pos_of_ne_zero (Ne.symm heq)
        change ∃ B ∈ krewerasBlocks T, (0 : Fin (k + 1)) ∈ B ∧ x' ∈ B
        rw [kreweras_same_iff_no_straddle T 0 x' hlt]
        intro B hB
        by_cases hBA : B = A
        · rw [hBA]; right; intro y hy; right; exact hx'_le y hy
        · by_cases hsome : ∃ y ∈ B, y < x'
          · left; obtain ⟨y₀, hy₀, hy₀lt⟩ := hsome
            intro y hy; refine ⟨Fin.zero_le y, ?_⟩
            by_contra hge
            have hlt' : x' < y := lt_of_le_of_ne (not_lt.mp hge) fun h =>
              Finset.disjoint_left.mp ((cactusToNCPFun T).disjoint hA hB (Ne.symm hBA)) (outerIdx_mem A j') (by rw [← h] at hy; exact hy)
            have hlt_x : y < x := lt_of_le_of_ne (by change y.val ≤ x.val; have := y.isLt; omega) fun h =>
              Finset.disjoint_left.mp ((cactusToNCPFun T).disjoint hB hA hBA) hy (by rw [h]; exact outerIdx_mem A j)
            exact (cactusToNCPFun T).noncrossing B hB A hA hBA y₀ hy₀ y hy x' (outerIdx_mem A j') x (outerIdx_mem A j) ⟨hy₀lt, hlt', hlt_x⟩
          · right; intro y hy; right; exact not_lt.mp fun h => hsome ⟨y, hy, h⟩
      · have hrx : (finRot1 k x).val = x.val + 1 := by rw [finRot1_val_ite, if_neg hxk]
        have hlt : x' < finRot1 k x := by
          have h1 : x'.val ≤ x.val := hx'_le x (outerIdx_mem A j)
          change x'.val < (finRot1 k x).val; omega
        change ∃ B ∈ krewerasBlocks T, finRot1 k x ∈ B ∧ x' ∈ B
        simp_rw [and_comm (a := finRot1 k x ∈ _)]
        rw [kreweras_same_iff_no_straddle T x' (finRot1 k x) hlt]
        intro B hB
        by_cases hBA : B = A
        · rw [hBA]; left; intro y hy
          exact ⟨hx'_le y hy, by have h1 : y.val ≤ x.val := hx_ge y hy; change y.val < (finRot1 k x).val; omega⟩
        · by_cases hsome : ∃ y ∈ B, x' ≤ y ∧ y < finRot1 k x
          · left; obtain ⟨y₀, hy₀, h1, h2⟩ := hsome
            have hy₀_gt : x' < y₀ := lt_of_le_of_ne h1 fun h =>
              Finset.disjoint_left.mp ((cactusToNCPFun T).disjoint hA hB (Ne.symm hBA)) (outerIdx_mem A j') (by rw [← h] at hy₀; exact hy₀)
            have hy₀_lt : y₀ < x := lt_of_le_of_ne (by change y₀.val ≤ x.val; have : y₀.val < (finRot1 k x).val := h2; omega) fun h =>
              Finset.disjoint_left.mp ((cactusToNCPFun T).disjoint hB hA hBA) hy₀ (by rw [h]; exact outerIdx_mem A j)
            intro y hy; by_contra hn
            by_cases hyl : y < x'
            · exact (cactusToNCPFun T).noncrossing B hB A hA hBA y hy y₀ hy₀ x' (outerIdx_mem A j') x (outerIdx_mem A j) ⟨hyl, hy₀_gt, hy₀_lt⟩
            · have hy_ge : finRot1 k x ≤ y := not_lt.mp fun h2' => hn ⟨not_lt.mp hyl, h2'⟩
              have hy_gt : x < y := by change x.val < y.val; have : (finRot1 k x).val ≤ y.val := hy_ge; omega
              exact (cactusToNCPFun T).noncrossing A hA B hB (Ne.symm hBA) x' (outerIdx_mem A j') x (outerIdx_mem A j) y₀ hy₀ y hy ⟨hy₀_gt, hy₀_lt, hy_gt⟩
          · right; intro y hy
            by_cases h1 : y < x'
            · exact Or.inl h1
            · right; exact not_lt.mp fun h2 => hsome ⟨y, hy, not_lt.mp h1, h2⟩

/-- Whenever `αs : Fin (k + 1) → Fin J₀` is constant on every Kreweras block of `T`,
`outerBlockLabels (A.image (revFlipPerm k)) (αs ∘ Fin.rev)` is a cyclic shift of
`(outerBlockLabels A αs) ∘ Fin.rev` for every `A ∈ cactusBlockSet T`. -/
private theorem outerBlockLabels_revFlipPerm_shift {k J₀ : ℕ} (T : RootedCactus (k + 1))
    (αs : Fin (k + 1) → Fin J₀) (hconst : ∀ B ∈ krewerasBlocks T, ∀ a ∈ B, ∀ b ∈ B, αs a = αs b)
    {A : Finset (Fin (k + 1))} (hA : A ∈ cactusBlockSet T) :
    have hcard : (A.image (revFlipPerm k)).card = A.card := Finset.card_image_of_injective A (revFlipPerm k).injective
    have hpos : 0 < A.card := Finset.card_pos.mpr ((cactusToNCPFun T).nonempty A hA)
    ∃ s : ℕ, ∀ i : Fin (A.image (revFlipPerm k)).card,
      outerBlockLabels (A.image (revFlipPerm k)) (fun z => αs (Fin.rev z)) i =
        outerBlockLabels A αs (Fin.rev ⟨((i.cast hcard).val + s) % A.card, Nat.mod_lt _ hpos⟩) := by
  intro hcard hpos
  let φ := revFlipPerm k
  have hblk_shift : ∀ j : Fin A.card,
      αs (finRot1 k (outerIdx A j)) = αs (outerIdx A ⟨(j.val + 1) % A.card, Nat.mod_lt _ hpos⟩) := fun j => by
    obtain ⟨B, hB, h1, h2⟩ := sameKreweras_block_next T hA j
    exact hconst B hB _ h1 _ h2
  by_cases hkA : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ A
  · let fFun : Fin A.card → Fin (k + 1) := fun j =>
      if h : j.val + 1 < A.card then φ (outerIdx A ⟨A.card - 2 - j.val, by omega⟩)
      else φ (outerIdx A ⟨A.card - 1, by omega⟩)
    have hmaxA : outerIdx A ⟨A.card - 1, by omega⟩ = ⟨k, Nat.lt_succ_self k⟩ := by
      obtain ⟨r, hr⟩ := outerIdx_surj A hkA
      have hle : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≤ outerIdx A ⟨A.card - 1, by omega⟩ :=
        hr ▸ (outerIdx_strictMono A).monotone (by change r.val ≤ A.card - 1; have := r.isLt; omega)
      exact Fin.ext (le_antisymm (Nat.le_of_lt_succ (outerIdx A _).isLt) hle)
    have hlt_k : ∀ t : Fin A.card, t.val + 1 < A.card → (outerIdx A t).val < k := fun t ht => by
      have h1 : outerIdx A t < outerIdx A ⟨A.card - 1, by omega⟩ :=
        outerIdx_strictMono A (by change t.val < A.card - 1; omega)
      rw [hmaxA] at h1; exact h1
    have hfStrict : StrictMono fFun := fun x y hxy => by
      dsimp only [fFun]
      split_ifs with hx hy hy
      · have hxlt : (outerIdx A ⟨A.card - 2 - x.val, by omega⟩).val < k :=
          hlt_k ⟨A.card - 2 - x.val, by omega⟩ (by dsimp only; omega)
        have hylt : (outerIdx A ⟨A.card - 2 - y.val, by omega⟩).val < k :=
          hlt_k ⟨A.card - 2 - y.val, by omega⟩ (by dsimp only; omega)
        have h1 := (revFlipPerm_cases k _).1 hxlt
        have h2 := (revFlipPerm_cases k _).1 hylt
        have h3 : (outerIdx A ⟨A.card - 2 - y.val, by omega⟩).val < (outerIdx A ⟨A.card - 2 - x.val, by omega⟩).val :=
          outerIdx_strictMono A (show (⟨A.card - 2 - y.val, by omega⟩ : Fin A.card) < ⟨A.card - 2 - x.val, by omega⟩ by
            change A.card - 2 - y.val < A.card - 2 - x.val; have : x.val < y.val := hxy; omega)
        change (φ _).val < (φ _).val; rw [h1, h2]; omega
      · rw [hmaxA]
        have hxlt : (outerIdx A ⟨A.card - 2 - x.val, by omega⟩).val < k :=
          hlt_k ⟨A.card - 2 - x.val, by omega⟩ (by dsimp only; omega)
        have h1 := (revFlipPerm_cases k _).1 hxlt
        have h2 := (revFlipPerm_cases k ⟨k, Nat.lt_succ_self k⟩).2 rfl
        change (φ _).val < (φ _).val; rw [h1, h2]; omega
      · exfalso; have := x.isLt; have := y.isLt; have : x.val < y.val := hxy; omega
      · exfalso; have := x.isLt; have := y.isLt; have : x.val < y.val := hxy; omega
    have hemb : ∀ j : Fin A.card, (A.image φ).orderEmbOfFin hcard j = fFun j := fun j =>
      (congrFun (Finset.orderEmbOfFin_unique hcard (fun t => by
        dsimp only [fFun]; split_ifs <;> exact Finset.mem_image.mpr ⟨outerIdx A _, outerIdx_mem A _, rfl⟩) hfStrict) j).symm
    refine ⟨0, fun i => ?_⟩
    unfold outerBlockLabels
    rw [outerIdx_eq_orderEmbOfFin, orderEmbOfFin_cast (A.image φ) rfl hcard hcard i, hemb (i.cast hcard)]
    dsimp only [fFun]
    split_ifs with hi
    · rw [revFlipPerm_rev_eq, hblk_shift ⟨A.card - 2 - (i.cast hcard).val, by omega⟩]
      congr 2; apply Fin.ext
      have hilt : i.val < A.card := by simpa using (i.cast hcard).isLt
      simp only [Fin.val_cast] at hi
      simp only [Fin.rev, Fin.val_cast, Nat.add_zero]
      rw [Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [revFlipPerm_rev_eq, hblk_shift ⟨A.card - 1, by omega⟩]
      congr 2; apply Fin.ext
      have hival : i.val = A.card - 1 := by have := (i.cast hcard).isLt; simp at this hi; omega
      simp only [Fin.rev, Fin.val_cast, Nat.add_zero, hival, Nat.mod_eq_of_lt (by omega : A.card - 1 < A.card)]
      rw [show A.card - 1 + 1 = A.card by omega, Nat.mod_self]; omega
  · have hlt_k : ∀ x ∈ A, x.val < k := fun x hx =>
      lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) fun h =>
        hkA (by rwa [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = x from Fin.ext h.symm])
    let fFun : Fin A.card → Fin (k + 1) := fun j => φ (outerIdx A (Fin.rev j))
    have hfStrict : StrictMono fFun := fun x y hxy => by
      dsimp only [fFun]
      have hxlt : (outerIdx A (Fin.rev x)).val < k := hlt_k _ (outerIdx_mem A (Fin.rev x))
      have hylt : (outerIdx A (Fin.rev y)).val < k := hlt_k _ (outerIdx_mem A (Fin.rev y))
      have h1 := (revFlipPerm_cases k _).1 hxlt
      have h2 := (revFlipPerm_cases k _).1 hylt
      have h3 : (outerIdx A (Fin.rev y)).val < (outerIdx A (Fin.rev x)).val :=
        outerIdx_strictMono A (Fin.rev_lt_rev.mpr hxy)
      change (φ _).val < (φ _).val; rw [h1, h2]; omega
    have hemb : ∀ j : Fin A.card, (A.image φ).orderEmbOfFin hcard j = fFun j := fun j =>
      (congrFun (Finset.orderEmbOfFin_unique hcard (fun t => Finset.mem_image.mpr ⟨outerIdx A _, outerIdx_mem A _, rfl⟩) hfStrict) j).symm
    refine ⟨A.card - 1, fun i => ?_⟩
    unfold outerBlockLabels
    rw [outerIdx_eq_orderEmbOfFin, orderEmbOfFin_cast (A.image φ) rfl hcard hcard i, hemb (i.cast hcard)]
    dsimp only [fFun]
    rw [revFlipPerm_rev_eq, hblk_shift (Fin.rev (i.cast hcard))]
    congr 2; apply Fin.ext
    have hilt : i.val < A.card := by simpa using (i.cast hcard).isLt
    simp only [Fin.rev, Fin.val_cast]
    by_cases hi0 : i.val = 0
    · simp only [hi0, zero_add]
      rw [show A.card - 1 + 1 = A.card by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega), show (i.val + (A.card - 1)) % A.card = i.val - 1 by
        have hrew : i.val + (A.card - 1) = (i.val - 1) + A.card := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      omega

private theorem normCumulantArray_cycShift {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    {p : ℕ} (hp : 0 < p) (s : ℕ) (v : Fin p → Fin J₀) :
    normCumulantArray J₀ m p (fun j => v ⟨(j.val + s) % p, Nat.mod_lt _ hp⟩) =
      normCumulantArray J₀ m p v := by
  induction s with
  | zero => congr 1; funext j; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
  | succ n ih =>
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
    have hstep : normCumulantArray J₀ m p (fun j => v ⟨(j.val + (n + 1)) % p, Nat.mod_lt _ hp⟩) =
        normCumulantArray J₀ m p (fun j => v ⟨(j.val + n) % p, Nat.mod_lt _ hp⟩) := by
      have hgen' : ∀ {q : ℕ} (hq : q = r + 1) (w : Fin q → Fin J₀),
          normCumulantArray J₀ m q (fun j => w ⟨(j.val + 1) % q, Nat.mod_lt _ (by omega)⟩) =
            normCumulantArray J₀ m q w := by
        intro q hq w; subst hq
        have hfun' : (fun j : Fin (r + 1) => w ⟨(j.val + 1) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩) =
            fun j : Fin (r + 1) => w (finRot1 r j) := by
          funext j; congr 1; apply Fin.ext
          change (j.val + 1) % (r + 1) = (j + (1 : Fin (r + 1))).val
          by_cases hr0 : r = 0
          · subst hr0; simp
          · have h1' : (1 : Fin (r + 1)).val = 1 := Nat.mod_eq_of_lt (show 1 < r + 1 by omega)
            rw [Fin.val_add, h1']
        rw [hfun']; exact normCumulantArray_cyclic hJ₀ m hm_cyc r w
      have hfun : (fun j : Fin p => v ⟨(j.val + (n + 1)) % p, Nat.mod_lt _ hp⟩) =
          fun j : Fin p => (fun z : Fin p => v ⟨(z.val + n) % p, Nat.mod_lt _ hp⟩)
            ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ := by
        funext j; congr 1; apply Fin.ext
        simp only [Nat.mod_add_mod]; congr 1; omega
      rw [hfun]; exact hgen' hr (fun z : Fin p => v ⟨(z.val + n) % p, Nat.mod_lt _ hp⟩)
    exact hstep.trans ih

private theorem cumulantProd_eq_prod_blockSet (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    ∀ {r : ℕ} (T : RootedCactus r) (βs : Fin r → Fin J₀),
      cumulantProd J₀ m T βs = ∏ A ∈ cactusBlockSet T, normCumulantArray J₀ m A.card (outerBlockLabels A βs) := by
  have hgap_nm : ∀ {k : ℕ} (V : Finset (Fin (k + 1))) (s : Fin V.card) (i : Fin (gapLen V s)),
      gapEmbed V s i ∉ V := fun V s i hm => by
    have hlt : (outerIdx V s).val < (gapEmbed V s i).val ∧ (gapEmbed V s i).val < gapEnd V s := by
      have hi' := i.isLt; unfold gapLen gapStart at hi'; simp only [gapEmbed]; omega
    obtain ⟨r, hr'⟩ := outerIdx_surj V hm
    have hsr : s < r := by
      by_contra hle
      have h1 : (outerIdx V r).val ≤ (outerIdx V s).val := (outerIdx_strictMono V).monotone (not_lt.mp hle)
      rw [hr'] at h1; omega
    have hs1 : s.val + 1 < V.card := by have := r.isLt; have : s.val < r.val := hsr; omega
    have hge : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V r).val :=
      (outerIdx_strictMono V).monotone (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ r by change s.val + 1 ≤ r.val; have : s.val < r.val := hsr; omega)
    have hend : gapEnd V s = (outerIdx V ⟨s.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
    rw [hr'] at hge; omega
  have hgap_dj : ∀ {k : ℕ} (V : Finset (Fin (k + 1))) {s₁ s₂ : Fin V.card}, s₁ ≠ s₂ →
      ∀ (i₁ : Fin (gapLen V s₁)) (i₂ : Fin (gapLen V s₂)), gapEmbed V s₁ i₁ ≠ gapEmbed V s₂ i₂ := by
    intro k V s₁ s₂ hne i₁ i₂ he
    wlog hlt : s₁ < s₂ generalizing s₁ s₂ i₁ i₂
    · exact this hne.symm i₂ i₁ he.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hb1 : (outerIdx V s₁).val < (gapEmbed V s₁ i₁).val ∧ (gapEmbed V s₁ i₁).val < gapEnd V s₁ := by
      have := i₁.isLt; unfold gapLen gapStart at this; simp only [gapEmbed]; omega
    have hb2 : (outerIdx V s₂).val < (gapEmbed V s₂ i₂).val := by simp only [gapEmbed]; omega
    have hs1 : s₁.val + 1 < V.card := by have := s₂.isLt; have : s₁.val < s₂.val := hlt; omega
    have hm : (outerIdx V ⟨s₁.val + 1, hs1⟩).val ≤ (outerIdx V s₂).val :=
      (outerIdx_strictMono V).monotone (show (⟨s₁.val + 1, hs1⟩ : Fin V.card) ≤ s₂ by change s₁.val + 1 ≤ s₂.val; have : s₁.val < s₂.val := hlt; omega)
    have hend : gapEnd V s₁ = (outerIdx V ⟨s₁.val + 1, hs1⟩).val := by unfold gapEnd; rw [dif_pos hs1]
    have hv := congrArg Fin.val he; omega
  have hgap_sm : ∀ {k : ℕ} (V : Finset (Fin (k + 1))) (s : Fin V.card), StrictMono (gapEmbed V s) :=
    fun V s a b hab => by unfold gapEmbed; exact Nat.add_lt_add_left hab _
  have hblk_ne : ∀ {r : ℕ} (T : RootedCactus r), ∀ A ∈ cactusBlockSet T, A.Nonempty := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ihr =>
      intro T A hA
      cases T with
      | empty => simp [cactusBlockSet] at hA
      | @node r' V h0 ch =>
        simp only [cactusBlockSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hA
        rcases hA with rfl | ⟨s, hs⟩
        · exact ⟨0, h0⟩
        · split_ifs at hs with hpos
          · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hs
            exact (ihr (gapLen V s) (gapLen_lt V s) (ch s) A' hA').image _
          · simp at hs
  intro r
  induction r using Nat.strong_induction_on with
  | h r ihr =>
    intro T βs
    cases T with
    | empty => simp [cumulantProd, cactusBlockSet]
    | @node r' V h0 ch =>
      simp only [cumulantProd, cactusBlockSet]
      have hV_not : V ∉ Finset.univ.biUnion (fun s : Fin V.card =>
          if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
        intro hmem; obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hmem
        split_ifs at hs with hpos
        · obtain ⟨A', hA', heq⟩ := Finset.mem_image.mp hs
          obtain ⟨i, hi⟩ := hblk_ne (ch s) A' hA'
          exact hgap_nm V s i (Finset.mem_of_subset heq.le (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
        · simp at hs
      rw [Finset.prod_insert hV_not]; congr 1
      have hdisj : ((Finset.univ : Finset (Fin V.card)) : Set (Fin V.card)).PairwiseDisjoint (fun s =>
          if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
        intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro A h1 h2
        split_ifs at h1 with hp1
        · split_ifs at h2 with hp2
          · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨A₂, _, heq⟩ := Finset.mem_image.mp h2
            obtain ⟨i₁, hi₁⟩ := hblk_ne (ch s₁) A₁ hA₁
            obtain ⟨i₂, _, hi_eq⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩)
            exact hgap_dj V hne i₁ i₂ hi_eq.symm
          · simp at h2
        · simp at h1
      rw [Finset.prod_biUnion (by simpa using hdisj)]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs with hpos
      · rw [Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective (gapEmbed_injective V s) h),
          ihr (gapLen V s) (gapLen_lt V s) (ch s)]
        refine Finset.prod_congr rfl fun A _ => ?_
        have hcard := Finset.card_image_of_injective A (gapEmbed_injective V s)
        have hgen : ∀ {p q : ℕ} (hpq : p = q) (u : Fin p → Fin J₀) (v : Fin q → Fin J₀),
            (∀ i : Fin p, u i = v (i.cast hpq)) → normCumulantArray J₀ m p u = normCumulantArray J₀ m q v := by
          intro p q hpq u v huv; subst hpq; congr 1; funext i; exact huv i
        refine (hgen hcard _ _ fun i => ?_).symm
        have hemb : ∀ j : Fin A.card, (A.image (gapEmbed V s)).orderEmbOfFin hcard j = gapEmbed V s (outerIdx A j) := fun j =>
          (congrFun (Finset.orderEmbOfFin_unique hcard (fun t => Finset.mem_image.mpr ⟨outerIdx A t, outerIdx_mem A t, rfl⟩)
            ((hgap_sm V s).comp (outerIdx_strictMono A))) j).symm
        unfold outerBlockLabels
        rw [outerIdx_eq_orderEmbOfFin, orderEmbOfFin_cast (A.image (gapEmbed V s)) rfl hcard hcard i, hemb (i.cast hcard)]
      · simp

/-- Reversing `Fin r` conjugates `normCumulantArray J₀ m r` whenever `m` is cyclic and Hermitian
(`m l.reverse = star (m l)`), proved via the exact anti-cyclic involution `revFlipCactus`. -/
theorem normCumulantArray_herm_rev {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l)) :
    ∀ (r : ℕ) (αs : Fin r → Fin J₀),
      normCumulantArray J₀ m r (fun i => αs (Fin.rev i)) = star (normCumulantArray J₀ m r αs) := by
  have hgap_sm : ∀ {k : ℕ} (V : Finset (Fin (k + 1))) (s : Fin V.card), StrictMono (gapEmbed V s) :=
    fun V s a b hab => by unfold gapEmbed; exact Nat.add_lt_add_left hab _
  have hblk_ne : ∀ {r : ℕ} (T : RootedCactus r), ∀ A ∈ cactusBlockSet T, A.Nonempty := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ihr =>
      intro T A hA
      cases T with
      | empty => simp [cactusBlockSet] at hA
      | @node r' V h0 ch =>
        simp only [cactusBlockSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hA
        rcases hA with rfl | ⟨s, hs⟩
        · exact ⟨0, h0⟩
        · split_ifs at hs with hpos
          · obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hs
            exact (ihr (gapLen V s) (gapLen_lt V s) (ch s) A' hA').image _
          · simp at hs
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro αs
    cases r with
    | zero => simp [normCumulantArray, coarseCumulant]
    | succ k =>
      -- Express `coarseCondMoment J₀ m (List.ofFn βs)` as the exact cactus sum via `condNCMoment_allOld`!
      have hword_sum : ∀ βs : Fin (k + 1) → Fin J₀,
          coarseCondMoment J₀ m (List.ofFn βs) =
            ∑ T : RootedCactus (k + 1),
              ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T βs *
              ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) βs B).prod := by
        intro βs
        let nCell : Fin J₀ × Fin 1 → ℝ := fun _ => 1
        let w : List (WordFactor J₀ 1) := List.ofFn fun i => WordFactor.old (βs i)
        have hlen : w.length = k + 1 := List.length_ofFn
        have hne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        have hsplit : splitFirstJoint w = none := by
          have hno : ∀ x ∈ w, ∀ u, x ≠ WordFactor.joint u := fun x hx u => by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; simp
          cases hsp : splitFirstJoint w with
          | none => rfl
          | some p =>
            obtain ⟨a, u, b⟩ := p
            exact (hno _ (by rw [splitFirstJoint_some hsp]; simp) u rfl).elim
        have hres_eq : condNCMoment J₀ 1 nCell m w = coarseCondMoment J₀ m (List.ofFn βs) := by
          rw [condNCMoment_allOld hJ₀ 1 nCell m hne hsplit]; congr 1; simp only [w, List.map_ofFn]; congr 1
        rw [← hres_eq]; unfold condNCMoment
        let e : RootedCactus (k + 1) ≃ RootedCactus w.length := Equiv.cast (congrArg RootedCactus hlen.symm)
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hcast_val : condNCCactusVal J₀ 1 nCell m (e T) (fun i => w.get i) =
            condNCCactusVal J₀ 1 nCell m T (fun i => WordFactor.old (βs i)) := by
          have hgen : ∀ {a b : ℕ} (hab : a = b) (S : RootedCactus a)
              (f : Fin b → WordFactor J₀ 1) (g : Fin a → WordFactor J₀ 1),
              (∀ i : Fin a, g i = f (i.cast hab)) →
              condNCCactusVal J₀ 1 nCell m (Equiv.cast (congrArg RootedCactus hab) S) f =
              condNCCactusVal J₀ 1 nCell m S g := by
            intro a b hab S f g hfg; subst hab; congr 1; funext i; exact (hfg i).symm
          exact hgen hlen.symm T _ _ fun i => by
            dsimp only [w]; simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
        rw [hcast_val]; unfold condNCCactusVal
        rw [condNCCactusValAux_eq_core_mul_weight, FactorProd.one_mul,
          (krewerasBlocksCore_spec T).2.2.2.2 J₀ 1 hJ₀ 1 nCell m (fun i => WordFactor.old (βs i))]
        have hprod_old : ∀ (B : Finset (Fin (k + 1))), B.Nonempty →
            FactorProd.weight 1 nCell (blockFactorProd (fun i => WordFactor.old (βs i)) B) =
            krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) βs B := by
          intro B hB
          unfold blockFactorProd krewerasBlockWeight
          rw [dif_pos hB]
          have hfold : ∀ (L : List (Fin (k + 1))) (acc : FactorProd J₀ 1),
              FactorProd.weight 1 nCell (L.foldl (fun a i => FactorProd.mul a (.elem (.old (βs i)))) acc) =
              match acc with
              | .zero => 0
              | .one => match L with
                | [] => 1
                | i₀ :: rest => if ∀ j ∈ rest, βs j = βs i₀ then 1 else 0
              | .elem (.old α) => if ∀ j ∈ L, βs j = α then 1 else 0
              | .elem (.joint u) => if ∀ j ∈ L, βs j = u.1 then ((nCell u / (1 : ℝ) : ℝ) : ℂ) else 0 := by
            intro L
            induction L with
            | nil => intro acc; cases acc with
              | zero => rfl
              | one => rfl
              | elem f => cases f <;> simp [FactorProd.weight]
            | cons i₀ rest ihL =>
              intro acc; simp only [List.foldl_cons]
              cases acc with
              | zero => change FactorProd.weight 1 nCell (rest.foldl _ .zero) = 0; rw [ihL]
              | one => simp only [FactorProd.one_mul, ihL]
              | elem f =>
                cases f with
                | old α =>
                  change FactorProd.weight 1 nCell (rest.foldl _ (mulWordFactor (.old α) (.old (βs i₀)))) = _
                  dsimp only [mulWordFactor]
                  by_cases hα : α = βs i₀
                  · subst hα; rw [if_pos rfl, ihL]; simp
                  · rw [if_neg hα, ihL]; simp [Ne.symm hα]
                | joint u =>
                  change FactorProd.weight 1 nCell (rest.foldl _ (mulWordFactor (.joint u) (.old (βs i₀)))) = _
                  dsimp only [mulWordFactor]
                  by_cases hα : u.1 = βs i₀
                  · rw [if_pos hα, ihL]; simp [hα.symm]
                  · rw [if_neg hα, ihL]; simp [Ne.symm hα]
          rw [hfold B.toList .one]
          cases hL : B.toList with
          | nil => obtain ⟨i₀, hi₀⟩ := hB; exact (List.not_mem_nil (hL ▸ Finset.mem_toList.mpr hi₀)).elim
          | cons i₀ rest =>
            have hi₀ : i₀ ∈ B := Finset.mem_toList.mp (hL ▸ List.mem_cons_self)
            have hiff : (∀ j ∈ rest, βs j = βs i₀) ↔ (∀ x ∈ B, ∀ y ∈ B, βs x = βs y) := by
              constructor
              · intro h x hx y hy
                have hx' : x = i₀ ∨ x ∈ rest := List.mem_cons.mp (hL ▸ Finset.mem_toList.mpr hx)
                have hy' : y = i₀ ∨ y ∈ rest := List.mem_cons.mp (hL ▸ Finset.mem_toList.mpr hy)
                have h1 : βs x = βs i₀ := hx'.elim (congrArg βs) (h x)
                have h2 : βs y = βs i₀ := hy'.elim (congrArg βs) (h y)
                exact h1.trans h2.symm
              · intro h j hj
                have hjB : j ∈ B := Finset.mem_toList.mp (hL ▸ List.mem_cons_of_mem i₀ hj)
                exact h j hjB i₀ hi₀
            simp [hiff]
        have hrs_eq : rightSpineProd T (fun i => (WordFactor.old (βs i) : WordFactor J₀ 1)) =
            blockFactorProd (fun i => (WordFactor.old (βs i) : WordFactor J₀ 1)) (rightSpineSet T) :=
          (blockFactorProd_rightSpineSet T (fun i => (WordFactor.old (βs i) : WordFactor J₀ 1))).symm
        rw [hrs_eq, hprod_old (rightSpineSet T) ⟨0, zero_mem_rightSpineSet_loc _⟩]
        have hcore_eq : ((krewerasBlocksCore T).map fun B =>
              FactorProd.weight 1 nCell (blockFactorProd (fun i => WordFactor.old (βs i)) B)).prod =
            ((krewerasBlocksCore T).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) βs B).prod := by
          congr 1; refine List.map_congr_left fun B hB => hprod_old B ((krewerasBlocksCore_spec T).1 B hB)
        rw [hcore_eq]
        simp only [krewerasBlocks, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          WordFactor.oldLabel]
        ring
      -- Hermitian reversal of `coarseCondMoment J₀ m (List.ofFn αs)`!
      have hmom_rev : coarseCondMoment J₀ m (List.ofFn (fun i => αs (Fin.rev i))) =
          star (coarseCondMoment J₀ m (List.ofFn αs)) := by
        unfold coarseCondMoment
        have hlist : (List.ofFn fun i : Fin (k + 1) => αs (Fin.rev i)) = (List.ofFn αs).reverse := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
            congr 1; exact Fin.ext (by simp [Fin.rev])
        rw [hlist, hm_rev, star_mul']; simp
      -- Full-block cactus `Tfull` (`cactusBlockSet Tfull = {Finset.univ}`):
      have hord_univ : ∀ t : Fin (Finset.univ : Finset (Fin (k + 1))).card,
          outerIdx (Finset.univ : Finset (Fin (k + 1))) t = t.cast (Finset.card_fin (k + 1)) := fun t => by
        have hc := Finset.card_fin (k + 1)
        have hemb : ⇑((Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin hc) = id :=
          (Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) strictMono_id).symm
        have hcast_emb : (Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin rfl t =
            (Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin hc (t.cast hc) := by
          have hce : ∀ {a b : ℕ} (ha : (Finset.univ : Finset (Fin (k + 1))).card = a)
              (hb : (Finset.univ : Finset (Fin (k + 1))).card = b) (hab : a = b) (x : Fin a),
              (Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin ha x =
              (Finset.univ : Finset (Fin (k + 1))).orderEmbOfFin hb (x.cast hab) := by
            intro a b ha hb hab x; subst hab; rfl
          exact hce rfl hc hc t
        rw [outerIdx_eq_orderEmbOfFin, hcast_emb, hemb]; rfl
      have hgap0_univ : ∀ s : Fin (Finset.univ : Finset (Fin (k + 1))).card,
          gapLen (Finset.univ : Finset (Fin (k + 1))) s = 0 := fun s => by
        unfold gapLen gapStart gapEnd
        split_ifs with hs1
        · rw [hord_univ ⟨s.val + 1, hs1⟩, hord_univ s]; simp
        · rw [hord_univ s]
          have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := Finset.card_fin (k + 1)
          have hsc : s.val < k + 1 := lt_of_lt_of_eq s.isLt hcard
          have hs1' : ¬ s.val + 1 < k + 1 := fun h => hs1 (lt_of_lt_of_eq h hcard.symm)
          change (k + 1) - (s.val + 1) = 0; omega
      let Tfull : RootedCactus (k + 1) :=
        RootedCactus.node Finset.univ (Finset.mem_univ _) fun s => RootedCactus.empty.cast (hgap0_univ s).symm
      have hTfull_blk : cactusBlockSet Tfull = {Finset.univ} := by
        ext A; simp only [Tfull, cactusBlockSet, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_univ, true_and, or_iff_left_iff_imp]
        rintro ⟨s, hs⟩; split_ifs at hs with hpos
        · exact (Nat.ne_of_gt hpos (hgap0_univ s)).elim
        · simp at hs
      have hTfull_rev : revFlipCactus k Tfull = Tfull := by
        apply (cactusToNCP (k + 1)).injective; apply NoncrossingPartition.ext
        change cactusBlockSet (revFlipCactus k Tfull) = cactusBlockSet Tfull
        rw [cactusBlockSet_revFlipCactus, hTfull_blk, Finset.image_singleton]
        congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨revFlipPerm k x, revFlipPerm_invol k x⟩
      have hTfull_val : ∀ βs : Fin (k + 1) → Fin J₀,
          ((J₀ : ℂ) ^ (cumulantDegSum Tfull))⁻¹ * cumulantProd J₀ m Tfull βs *
            ((krewerasBlocks Tfull).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) βs B).prod =
          ((J₀ : ℂ) ^ k)⁻¹ * normCumulantArray J₀ m (k + 1) βs := fun βs => by
        have hdeg_full : cumulantDegSum Tfull = k := by
          dsimp only [Tfull]; rw [cumulantDegSum]
          have hsum0 : (∑ s : Fin (Finset.univ : Finset (Fin (k + 1))).card,
              if 0 < gapLen (Finset.univ : Finset (Fin (k + 1))) s then
                cumulantDegSum (RootedCactus.empty.cast (hgap0_univ s).symm) else 0) = 0 :=
            Finset.sum_eq_zero fun s _ => by rw [if_neg (by rw [hgap0_univ s]; omega)]
          rw [hsum0, add_zero, Finset.card_fin]; omega
        rw [hdeg_full, cumulantProd_eq_prod_blockSet, hTfull_blk, Finset.prod_singleton]
        have houter : normCumulantArray J₀ m (Finset.univ : Finset (Fin (k + 1))).card
              (outerBlockLabels (Finset.univ : Finset (Fin (k + 1))) βs) =
            normCumulantArray J₀ m (k + 1) βs := by
          have hc := Finset.card_fin (k + 1)
          have hgen : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → Fin J₀) (v : Fin b → Fin J₀),
              (∀ i : Fin a, u i = v (i.cast hab)) → normCumulantArray J₀ m a u = normCumulantArray J₀ m b v := by
            intro a b hab u v huv; subst hab; congr 1; funext i; exact huv i
          exact hgen hc _ _ fun i => by unfold outerBlockLabels; rw [hord_univ i]
        rw [houter]
        have hprod1 : ((krewerasBlocks Tfull).map fun B =>
              krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) βs B).prod = 1 := by
          rw [List.prod_eq_one]; intro x hx; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
          have hneB : B.Nonempty := by
            rcases List.mem_append.mp hB with hc | hr
            · exact (krewerasBlocksCore_spec Tfull).1 B hc
            · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet_loc _⟩
          obtain ⟨i₀, hi₀⟩ := hneB
          rw [krewerasBlockWeight_const_eq _ βs i₀ hi₀, if_pos]
          · simp
          · intro j hj; by_contra hne
            have hij : j ≠ i₀ := fun h => hne (congrArg βs h)
            have hcontra : ∀ a b : Fin (k + 1), a ∈ B → b ∈ B → a < b → False := fun a b ha hb hlt => by
              have hnostr := (kreweras_same_iff_no_straddle Tfull a b hlt).mp ⟨B, hB, ha, hb⟩
              rcases hnostr Finset.univ (hTfull_blk ▸ Finset.mem_singleton_self _) with h1 | h2
              · exact lt_irrefl b (h1 b (Finset.mem_univ _)).2
              · rcases h2 a (Finset.mem_univ _) with hlt1 | hge1
                · exact lt_irrefl a hlt1
                · exact not_lt_of_ge hge1 hlt
            rcases lt_or_gt_of_ne hij with hlt | hlt
            · exact hcontra j i₀ hj hi₀ hlt
            · exact hcontra i₀ j hi₀ hj hlt
        rw [hprod1, mul_one]
      -- For every `T ≠ Tfull`, every block `A ∈ cactusBlockSet T` has `A.card < k + 1`, so `ih` applies!
      have hproper_eq : ∀ T : RootedCactus (k + 1), T ≠ Tfull →
          ((J₀ : ℂ) ^ (cumulantDegSum (revFlipCactus k T)))⁻¹ *
            cumulantProd J₀ m (revFlipCactus k T) (fun i => αs (Fin.rev i)) *
            ((krewerasBlocks (revFlipCactus k T)).map fun B =>
              krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) (fun i => αs (Fin.rev i)) B).prod =
          star (((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T αs *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) αs B).prod) := by
        intro T hTne
        rw [cumulantDegSum_revFlipCactus, krewerasWeight_prod_revFlipCactus]
        rw [star_mul', star_mul']
        have hJ_star : star (((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹) = ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ := by
          simp
        rw [hJ_star]
        by_cases hkw0 : ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) αs B).prod = 0
        · simp [hkw0]
        · have hconst : ∀ B ∈ krewerasBlocks T, ∀ a ∈ B, ∀ b ∈ B, αs a = αs b := by
            intro B hB a ha b hb
            have hBn0 : krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) αs B ≠ 0 := fun h0 =>
              hkw0 (List.prod_eq_zero (List.mem_map.mpr ⟨B, hB, h0⟩))
            rw [krewerasBlockWeight_const_eq _ αs a ha] at hBn0
            by_cases hall : ∀ y ∈ B, αs y = αs a
            · exact (hall b hb).symm
            · rw [if_neg hall] at hBn0; exact (hBn0 rfl).elim
          congr 1; congr 1
          rw [cumulantProd_eq_prod_blockSet, cumulantProd_eq_prod_blockSet, cactusBlockSet_revFlipCactus,
            Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective (revFlipPerm k).injective h), star_prod]
          refine Finset.prod_congr rfl fun A hA => ?_
          have hA_ne : A.Nonempty := (cactusToNCPFun T).nonempty A hA
          have hA_pos : 0 < A.card := Finset.card_pos.mpr hA_ne
          have hA_lt : A.card < k + 1 := by
            by_contra hge
            have hA_le : A.card ≤ k + 1 := (Finset.card_le_univ A).trans_eq (Finset.card_fin (k + 1))
            have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by rw [Fintype.card_fin]; omega)
            have hblk_eq : cactusBlockSet T = {Finset.univ} := by
              ext B; simp only [Finset.mem_singleton]
              constructor
              · intro hB; by_contra hne
                obtain ⟨x, hx⟩ := (cactusToNCPFun T).nonempty B hB
                exact Finset.disjoint_left.mp ((cactusToNCPFun T).disjoint hB hA (by rw [hA_univ]; exact hne))
                  hx (hA_univ ▸ Finset.mem_univ x)
              · rintro rfl; exact hA_univ ▸ hA
            exact hTne ((cactusToNCP (k + 1)).injective (NoncrossingPartition.ext (hblk_eq.trans hTfull_blk.symm)))
          have hcard : (A.image (revFlipPerm k)).card = A.card := Finset.card_image_of_injective A (revFlipPerm k).injective
          obtain ⟨s, hs⟩ := outerBlockLabels_revFlipPerm_shift T αs hconst hA
          have hgen : ∀ {p q : ℕ} (hpq : p = q) (u : Fin p → Fin J₀) (v : Fin q → Fin J₀),
              (∀ i : Fin p, u i = v (i.cast hpq)) → normCumulantArray J₀ m p u = normCumulantArray J₀ m q v := by
            intro p q hpq u v huv; subst hpq; congr 1; funext i; exact huv i
          have h1 : normCumulantArray J₀ m (A.image (revFlipPerm k)).card
                (outerBlockLabels (A.image (revFlipPerm k)) (fun z => αs (Fin.rev z))) =
              normCumulantArray J₀ m A.card (fun j => outerBlockLabels A αs
                (Fin.rev ⟨(j.val + s) % A.card, Nat.mod_lt _ hA_pos⟩)) :=
            hgen hcard _ _ fun i => hs i
          rw [h1, normCumulantArray_cycShift hJ₀ m hm_cyc hA_pos s (fun j => outerBlockLabels A αs (Fin.rev j))]
          exact ih A.card hA_lt (outerBlockLabels A αs)
      -- Cancel `T ≠ Tfull` via `revFlipCactus k` and divide by `((J₀ : ℂ)^k)⁻¹ ≠ 0`!
      have hsum_eq : (∑ T : RootedCactus (k + 1),
            ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T (fun i => αs (Fin.rev i)) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) (fun i => αs (Fin.rev i)) B).prod) =
          star (∑ T : RootedCactus (k + 1),
            ((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T αs *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) αs B).prod) := by
        rw [← hword_sum (fun i => αs (Fin.rev i)), ← hword_sum αs, hmom_rev]
      rw [← (revFlipCactus k).sum_comp, ← Finset.add_sum_erase _ _ (Finset.mem_univ Tfull),
        hTfull_rev, hTfull_val (fun i => αs (Fin.rev i)),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Tfull), hTfull_val αs, star_add, star_sum] at hsum_eq
      have herase : (∑ T ∈ Finset.univ.erase Tfull,
            ((J₀ : ℂ) ^ (cumulantDegSum (revFlipCactus k T)))⁻¹ *
              cumulantProd J₀ m (revFlipCactus k T) (fun i => αs (Fin.rev i)) *
              ((krewerasBlocks (revFlipCactus k T)).map fun B =>
                krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) (fun i => αs (Fin.rev i)) B).prod) =
          ∑ T ∈ Finset.univ.erase Tfull,
            star (((J₀ : ℂ) ^ (cumulantDegSum T))⁻¹ * cumulantProd J₀ m T αs *
              ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun _ : Fin J₀ => (1 : ℝ)) αs B).prod) :=
        Finset.sum_congr rfl fun T hT => hproper_eq T (Finset.ne_of_mem_erase hT)
      rw [herase] at hsum_eq
      have hcancel := add_right_cancel hsum_eq
      have hJ_star : star (((J₀ : ℂ) ^ k)⁻¹ * normCumulantArray J₀ m (k + 1) αs) =
          ((J₀ : ℂ) ^ k)⁻¹ * star (normCumulantArray J₀ m (k + 1) αs) := by
        rw [star_mul']; simp
      rw [hJ_star] at hcancel
      have hJ₀_ne : ((J₀ : ℂ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hJ₀.ne'))
      exact mul_left_cancel₀ hJ₀_ne hcancel

/-- Cyclic invariance of `geodesicWordMeanFlatProb` under `finRot1`. -/
theorem geodesicWordMeanFlatProb_rot {k J₀ J : ℕ} (hJ₀ : 0 < J₀)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (xs : Fin (k + 1) → Fin J₀ × Fin J) :
    geodesicWordMeanFlatProb p m (fun i => xs (finRot1 k i)) = geodesicWordMeanFlatProb p m xs := by
  unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred
  simp only [↓reduceIte]
  conv_rhs => rw [← (rotCactus k).sum_comp]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [cumulantProdFlat_rotCactus hJ₀ m hm_cyc T (fun i => (xs i).1), krewerasWeight_prod_rotCactus p T xs]

/-- Exact Hermitian reversal of `geodesicWordMeanFlatProb` under `Fin.rev` via `revFlipCactus`. -/
theorem geodesicWordMeanFlatProb_rev {k J₀ J : ℕ} (hJ₀ : 0 < J₀)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (xs : Fin (k + 1) → Fin J₀ × Fin J) :
    geodesicWordMeanFlatProb p m (fun i => xs (Fin.rev i)) = star (geodesicWordMeanFlatProb p m xs) := by
  unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred
  simp only [↓reduceIte]
  rw [← (revFlipCactus k).sum_comp, star_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [krewerasWeight_prod_revFlipCactus p T xs, star_mul']
  by_cases hkw0 : ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod = 0
  · simp [hkw0]
  · have hconst : ∀ B ∈ krewerasBlocks T, ∀ a ∈ B, ∀ b ∈ B, (xs a).1 = (xs b).1 := by
      intro B hB a ha b hb
      have hBn0 : krewerasBlockWeight p xs B ≠ 0 := fun h0 =>
        hkw0 (List.prod_eq_zero (List.mem_map.mpr ⟨B, hB, h0⟩))
      rw [krewerasBlockWeight_const_eq p xs a ha] at hBn0
      by_cases hall : ∀ y ∈ B, xs y = xs a
      · exact congrArg Prod.fst (hall b hb).symm
      · rw [if_neg hall] at hBn0; exact (hBn0 rfl).elim
    congr 1
    rw [cumulantProdFlat_eq_prod_blockSet, cumulantProdFlat_eq_prod_blockSet, cactusBlockSet_revFlipCactus,
      Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective (revFlipPerm k).injective h), star_prod]
    refine Finset.prod_congr rfl fun A hA => ?_
    unfold blockCumulantFlat
    have hcard : (A.image (revFlipPerm k)).card = A.card := Finset.card_image_of_injective A (revFlipPerm k).injective
    have hpos : 0 < A.card := Finset.card_pos.mpr ((cactusToNCPFun T).nonempty A hA)
    by_cases hc2 : A.card = 2
    · rw [if_pos (hcard.trans hc2), if_pos hc2, star_one]
    · rw [if_neg (by omega), if_neg hc2]
      obtain ⟨s, hs⟩ := outerBlockLabels_revFlipPerm_shift T (fun z => (xs z).1) hconst hA
      have hgen : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → Fin J₀) (v : Fin b → Fin J₀),
          (∀ i : Fin a, u i = v (i.cast hab)) → normCumulantArray J₀ m a u = normCumulantArray J₀ m b v := by
        intro a b hab u v huv; subst hab; congr 1; funext i; exact huv i
      have h1 : normCumulantArray J₀ m (A.image (revFlipPerm k)).card
            (outerBlockLabels (A.image (revFlipPerm k)) (fun z => (xs (Fin.rev z)).1)) =
          normCumulantArray J₀ m A.card (fun j => outerBlockLabels A (fun z => (xs z).1)
            (Fin.rev ⟨(j.val + s) % A.card, Nat.mod_lt _ hpos⟩)) :=
        hgen hcard _ _ fun i => hs i
      rw [h1, normCumulantArray_cycShift hJ₀ m hm_cyc hpos s (fun j => outerBlockLabels A (fun z => (xs z).1) (Fin.rev j))]
      exact normCumulantArray_herm_rev hJ₀ m hm_cyc hm_rev A.card _

/-- Abstract off-block coefficient bundle `(mask, A, G)` for the flat-`κ₂` chart symbols. -/
structure SymData (J₀ J s h : ℕ) where
  mask : Fin J₀ × Fin J → Fin J₀ × Fin J → Prop
  A : Fin J₀ × Fin J → Fin J₀ × Fin J → (HsHead s h →ₗ[ℝ] ℂ)
  G : Fin J₀ × Fin J → Fin J₀ × Fin J → (HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] ℝ)
  G_symm : ∀ u v ξ η, G u v ξ η = G u v η ξ

/-- Projected-curvature bilinear form `C_{uv}(ξ, η) = G_{uv}(ξ, η) - Re(star(A_{uv}(ξ)) * A_{uv}(η))`. -/
def symC {J₀ J s h : ℕ} (sd : SymData J₀ J s h) (u v : Fin J₀ × Fin J) :
    HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] ℝ where
  toFun ξ :=
    { toFun := fun η => sd.G u v ξ η - (star (sd.A u v ξ) * sd.A u v η).re
      map_add' := fun η₁ η₂ => by rw [map_add, map_add, mul_add, Complex.add_re]; ring
      map_smul' := fun c η => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [map_smul, map_smul, smul_eq_mul, Complex.real_smul, ← mul_assoc, mul_comm _ (c : ℂ),
          mul_assoc, Complex.re_ofReal_mul]; ring }
  map_add' ξ₁ ξ₂ := by
    ext η; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [map_add, LinearMap.add_apply, map_add, star_add, add_mul, Complex.add_re]; ring
  map_smul' c ξ := by
    ext η; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul, Complex.real_smul, StarMul.star_mul,
      Complex.star_def, Complex.conj_ofReal, mul_comm _ (c : ℂ), mul_assoc, Complex.re_ofReal_mul]; ring

theorem symC_symm {J₀ J s h : ℕ} (sd : SymData J₀ J s h) (u v : Fin J₀ × Fin J) (ξ η : HsHead s h) :
    symC sd u v ξ η = symC sd u v η ξ := by
  dsimp only [symC, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sd.G_symm]; congr 1
  have h1 : star (sd.A u v ξ) * sd.A u v η = star (star (sd.A u v η) * sd.A u v ξ) := by
    rw [StarMul.star_mul, star_star, mul_comm]
  rw [h1, Complex.star_def, Complex.conj_re]

/-- Value-level chart normalizer and symbols `(symInvSqrt, symAlpha, symBeta)`. -/
def symInvSqrt {J₀ J s h : ℕ} (sd : SymData J₀ J s h) (u v : Fin J₀ × Fin J) (ξ : HsHead s h) : ℝ :=
  (Real.sqrt (1 + symC sd u v ξ ξ))⁻¹

def symAlpha {J₀ J s h : ℕ} (sd : SymData J₀ J s h) (ξ : HsHead s h) (u v : Fin J₀ × Fin J) : ℂ :=
  if sd.mask u v then ((symInvSqrt sd u v ξ : ℝ) : ℂ) * (1 - sd.A u v ξ) else 1

def symBeta {J₀ J s h : ℕ} (sd : SymData J₀ J s h) (ξ : HsHead s h) (u v : Fin J₀ × Fin J) : ℂ :=
  if sd.mask u v then ((symInvSqrt sd u v ξ : ℝ) : ℂ) else 0

/-- Flat-`κ₂` linear off-block coefficient `flatA hl hJ p m u v : HsHead s h →ₗ[ℝ] ℂ`. -/
def flatA {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (u v : Fin J₀ × Fin J) :
    HsHead s h →ₗ[ℝ] ℂ where
  toFun ξ :=
    if u ≠ v ∧ 0 < p u ∧ 0 < p v then
      4 * (((p u * p v : ℝ) : ℂ))⁻¹ *
      ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
        cellDressedTensor hl hJ ξ.toSub.val u w t v *
        geodesicWordMeanFlatProb p m ![u, w, t, v]
    else 0
  map_add' ξ₁ ξ₂ := by
    split_ifs
    · simp_rw [HsHead.add_toSub, Submodule.coe_add, cellDressedTensor_add, add_mul,
        Finset.sum_add_distrib, mul_add]
    · simp
  map_smul' c ξ := by
    simp only [RingHom.id_apply, Complex.real_smul]
    split_ifs
    · simp_rw [HsHead.smul_toSub, Submodule.coe_smul, cellDressedTensor_smul_real, mul_assoc,
        ← Finset.mul_sum]; ring
    · simp

/-- Unsymmetrized flat-`κ₂` bilinear `k = 6` form `flatGammaRaw`. -/
def flatGammaRaw {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) {h : ℕ}
    (χ ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) : ℂ :=
  if u ≠ v ∧ 0 < p u ∧ 0 < p v then
    16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
    ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
      star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
      geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']
  else 0

/-- Symmetrized real flat-`κ₂` bilinear Gram form `flatGammaSymm`. -/
def flatGammaSymm {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (u v : Fin J₀ × Fin J) :
    HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] ℝ where
  toFun χ :=
    { toFun := fun ξ =>
        ((flatGammaRaw hl hJ p m χ.toSub.val ξ.toSub.val u v).re +
         (flatGammaRaw hl hJ p m ξ.toSub.val χ.toSub.val u v).re) / 2
      map_add' := fun ξ₁ ξ₂ => by
        unfold flatGammaRaw; split_ifs
        · simp only [HsHead.add_toSub, Submodule.coe_add, cellDressedTensor_add, star_add, mul_add,
            add_mul, Finset.sum_add_distrib, Complex.add_re]; ring
        · simp
      map_smul' := fun c ξ => by
        simp only [RingHom.id_apply, smul_eq_mul]; unfold flatGammaRaw; split_ifs
        · have h1 : (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
              ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
                cellDressedTensor hl hJ (c • ξ).toSub.val u w t v *
                geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']).re =
              c * (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
              ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
                cellDressedTensor hl hJ ξ.toSub.val u w t v *
                geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']).re := by
            simp only [HsHead.smul_toSub, Submodule.coe_smul, cellDressedTensor_smul_real]
            have hpull : ∀ w t t' w',
                star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
                  ((c : ℂ) * cellDressedTensor hl hJ ξ.toSub.val u w t v) *
                  geodesicWordMeanFlatProb p m ![u, w, t, v, t', w'] =
                (c : ℂ) * (star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
                  cellDressedTensor hl hJ ξ.toSub.val u w t v *
                  geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']) := fun _ _ _ _ => by ring
            simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, Complex.re_ofReal_mul]
          have h2 : (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
              ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ (c • ξ).toSub.val u w' t' v) *
                cellDressedTensor hl hJ χ.toSub.val u w t v *
                geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']).re =
              c * (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
              ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
                cellDressedTensor hl hJ χ.toSub.val u w t v *
                geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']).re := by
            simp only [HsHead.smul_toSub, Submodule.coe_smul, cellDressedTensor_smul_real]
            have hpull : ∀ w t t' w',
                star ((c : ℂ) * cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
                  cellDressedTensor hl hJ χ.toSub.val u w t v *
                  geodesicWordMeanFlatProb p m ![u, w, t, v, t', w'] =
                (c : ℂ) * (star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
                  cellDressedTensor hl hJ χ.toSub.val u w t v *
                  geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']) := fun _ _ _ _ => by
              rw [StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
            simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, Complex.re_ofReal_mul]
          rw [h1, h2]; ring
        · simp }
  map_add' χ₁ χ₂ := by
    ext ξ; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    unfold flatGammaRaw; split_ifs
    · simp only [HsHead.add_toSub, Submodule.coe_add, cellDressedTensor_add, star_add, mul_add,
        add_mul, Finset.sum_add_distrib, Complex.add_re]; ring
    · simp
  map_smul' c χ := by
    ext ξ; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    unfold flatGammaRaw; split_ifs
    · have h1 : (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
          ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ (c • χ).toSub.val u w' t' v) *
            cellDressedTensor hl hJ ξ.toSub.val u w t v *
            geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']).re =
          c * (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
          ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
            cellDressedTensor hl hJ ξ.toSub.val u w t v *
            geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']).re := by
        simp only [HsHead.smul_toSub, Submodule.coe_smul, cellDressedTensor_smul_real]
        have hpull : ∀ w t t' w',
            star ((c : ℂ) * cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
              cellDressedTensor hl hJ ξ.toSub.val u w t v *
              geodesicWordMeanFlatProb p m ![u, w, t, v, t', w'] =
            (c : ℂ) * (star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
              cellDressedTensor hl hJ ξ.toSub.val u w t v *
              geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']) := fun _ _ _ _ => by
          rw [StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
        simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, Complex.re_ofReal_mul]
      have h2 : (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
          ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
            cellDressedTensor hl hJ (c • χ).toSub.val u w t v *
            geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']).re =
          c * (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
          ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
            cellDressedTensor hl hJ χ.toSub.val u w t v *
            geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']).re := by
        simp only [HsHead.smul_toSub, Submodule.coe_smul, cellDressedTensor_smul_real]
        have hpull : ∀ w t t' w',
            star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
              ((c : ℂ) * cellDressedTensor hl hJ χ.toSub.val u w t v) *
              geodesicWordMeanFlatProb p m ![u, w, t, v, t', w'] =
            (c : ℂ) * (star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
              cellDressedTensor hl hJ χ.toSub.val u w t v *
              geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']) := fun _ _ _ _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, Complex.re_ofReal_mul]
      rw [h1, h2]; ring
    · simp

/-- Flat-`κ₂` geodesic `SymData` for a cell probability law `p` and coarse moments `m`. -/
def flatSymData {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) : SymData J₀ J s h where
  mask u v := u ≠ v ∧ 0 < p u ∧ 0 < p v
  A u v := flatA hl hJ p m u v
  G u v := flatGammaSymm hl hJ p m u v
  G_symm u v χ ξ := by dsimp only [flatGammaSymm, LinearMap.coe_mk, AddHom.coe_mk]; ring

theorem cellDressedTensor_star_rev {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    {ξ : HeadIdx4 h → ℂ} (hξ : IsHermCyclic h ξ) (u w t v : Fin J₀ × Fin J) :
    star (cellDressedTensor hl hJ ξ u w t v) = cellDressedTensor hl hJ ξ v t w u := by
  unfold cellDressedTensor
  rw [star_mul', profileVal_revConj lam hξ]
  have hG : nativeGKernel lam (newCellRep hl hJ u.2) (newCellRep hl hJ w.2) *
        nativeGKernel lam (newCellRep hl hJ w.2) (newCellRep hl hJ t.2) *
        nativeGKernel lam (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
        nativeGKernel lam (newCellRep hl hJ v.2) (newCellRep hl hJ u.2) =
      nativeGKernel lam (newCellRep hl hJ v.2) (newCellRep hl hJ t.2) *
        nativeGKernel lam (newCellRep hl hJ t.2) (newCellRep hl hJ w.2) *
        nativeGKernel lam (newCellRep hl hJ w.2) (newCellRep hl hJ u.2) *
        nativeGKernel lam (newCellRep hl hJ u.2) (newCellRep hl hJ v.2) := by
    rw [nativeGKernel_symm lam (newCellRep hl hJ u.2) (newCellRep hl hJ w.2),
      nativeGKernel_symm lam (newCellRep hl hJ w.2) (newCellRep hl hJ t.2),
      nativeGKernel_symm lam (newCellRep hl hJ t.2) (newCellRep hl hJ v.2),
      nativeGKernel_symm lam (newCellRep hl hJ v.2) (newCellRep hl hJ u.2)]
    ring
  rw [hG]; simp

theorem flatA_swap {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (u v : Fin J₀ × Fin J) (ξ : HsHead s h) :
    flatA hl hJ p m v u ξ = star (flatA hl hJ p m u v ξ) := by
  dsimp only [flatA, LinearMap.coe_mk, AddHom.coe_mk]
  have hiff : (v ≠ u ∧ 0 < p v ∧ 0 < p u) ↔ (u ≠ v ∧ 0 < p u ∧ 0 < p v) := by tauto
  by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
  · rw [if_pos (hiff.mpr hcond), if_pos hcond, star_mul', star_mul', star_sum]
    have hpref : (4 : ℂ) * (((p v * p u : ℝ) : ℂ))⁻¹ = star (4 : ℂ) * star ((((p u * p v : ℝ) : ℂ))⁻¹) := by
      simp [mul_comm]
    rw [hpref]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_; rw [star_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [star_mul', cellDressedTensor_star_rev hl hJ ξ.toSub.property u t w v,
      ← geodesicWordMeanFlatProb_rev hJ₀ p m hm_cyc hm_rev ![u, t, w, v]]
    congr 1; congr 1; funext i; fin_cases i <;> rfl
  · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, star_zero]

theorem flatGammaRaw_diag_eq_symm {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (u v : Fin J₀ × Fin J) (ξ : HsHead s h) :
    flatGammaRaw hl hJ p m ξ.toSub.val ξ.toSub.val u v =
      ((flatGammaSymm hl hJ p m u v ξ ξ : ℝ) : ℂ) := by
  have hreal : star (flatGammaRaw hl hJ p m ξ.toSub.val ξ.toSub.val u v) =
      flatGammaRaw hl hJ p m ξ.toSub.val ξ.toSub.val u v := by
    unfold flatGammaRaw
    split_ifs with hcond
    · rw [star_mul', star_mul']
      have hpref : star (16 : ℂ) * star ((((p u * p v : ℝ) : ℂ))⁻¹) = 16 * (((p u * p v : ℝ) : ℂ))⁻¹ := by
        simp
      rw [hpref]; congr 1; rw [star_sum]
      have hswap : ∀ w t t' w' : Fin J₀ × Fin J,
          star (geodesicWordMeanFlatProb p m ![u, w, t, v, t', w']) =
            geodesicWordMeanFlatProb p m ![u, w', t', v, t, w] := fun w t t' w' => by
        rw [← geodesicWordMeanFlatProb_rev hJ₀ p m hm_cyc hm_rev ![u, w, t, v, t', w']]
        have hrot := geodesicWordMeanFlatProb_rot hJ₀ p m hm_cyc ![u, w', t', v, t, w]
        rw [← hrot]; congr 1; funext i; fin_cases i <;> rfl
      let e : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ≃
          (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) :=
        { toFun := fun ⟨w, t, t', w'⟩ => ⟨w', t', t, w⟩
          invFun := fun ⟨w', t', t, w⟩ => ⟨w, t, t', w'⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      calc ∑ w, star (∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) *
              cellDressedTensor hl hJ ξ.toSub.val u w t v *
              geodesicWordMeanFlatProb p m ![u, w, t, v, t', w'])
          = ∑ w, ∑ t, ∑ t', ∑ w',
              star (cellDressedTensor hl hJ ξ.toSub.val u w t v) *
              cellDressedTensor hl hJ ξ.toSub.val u w' t' v *
              geodesicWordMeanFlatProb p m ![u, w', t', v, t, w] := by
            refine Finset.sum_congr rfl fun w _ => ?_; rw [star_sum]
            refine Finset.sum_congr rfl fun t _ => ?_; rw [star_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_; rw [star_sum]
            refine Finset.sum_congr rfl fun w' _ => ?_
            rw [star_mul', star_mul', star_star, hswap w t t' w']; ring
        _ = ∑ q : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
              star (cellDressedTensor hl hJ ξ.toSub.val u q.1 q.2.1 v) *
              cellDressedTensor hl hJ ξ.toSub.val u q.2.2.2 q.2.2.1 v *
              geodesicWordMeanFlatProb p m ![u, q.2.2.2, q.2.2.1, v, q.2.1, q.1] := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ q : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
              star (cellDressedTensor hl hJ ξ.toSub.val u (e q).1 (e q).2.1 v) *
              cellDressedTensor hl hJ ξ.toSub.val u (e q).2.2.2 (e q).2.2.1 v *
              geodesicWordMeanFlatProb p m ![u, (e q).2.2.2, (e q).2.2.1, v, (e q).2.1, (e q).1] :=
            (e.sum_comp _).symm
        _ = _ := by dsimp only [e, Equiv.coe_fn_mk]; simp only [Fintype.sum_prod_type]
    · simp
  have hre : ((flatGammaRaw hl hJ p m ξ.toSub.val ξ.toSub.val u v).re : ℂ) =
      flatGammaRaw hl hJ p m ξ.toSub.val ξ.toSub.val u v := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at him
      simp; linarith
  dsimp only [flatGammaSymm, LinearMap.coe_mk, AddHom.coe_mk]
  push_cast; rw [hre]; ring

theorem flatGammaSymm_swap {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (u v : Fin J₀ × Fin J) (ξ : HsHead s h) :
    flatGammaSymm hl hJ p m v u ξ ξ = flatGammaSymm hl hJ p m u v ξ ξ := by
  have hraw : flatGammaRaw hl hJ p m ξ.toSub.val ξ.toSub.val v u =
      flatGammaRaw hl hJ p m ξ.toSub.val ξ.toSub.val u v := by
    unfold flatGammaRaw
    have hiff : (v ≠ u ∧ 0 < p v ∧ 0 < p u) ↔ (u ≠ v ∧ 0 < p u ∧ 0 < p v) := by tauto
    by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
    · rw [if_pos (hiff.mpr hcond), if_pos hcond, show p v * p u = p u * p v by ring]; congr 1
      have hrot3 : ∀ w t t' w' : Fin J₀ × Fin J,
          geodesicWordMeanFlatProb p m ![v, t', w', u, w, t] =
            geodesicWordMeanFlatProb p m ![u, w, t, v, t', w'] := fun w t t' w' => by
        have h1 := geodesicWordMeanFlatProb_rot hJ₀ p m hm_cyc ![u, w, t, v, t', w']
        have h2 := geodesicWordMeanFlatProb_rot hJ₀ p m hm_cyc ![w, t, v, t', w', u]
        have h3 := geodesicWordMeanFlatProb_rot hJ₀ p m hm_cyc ![t, v, t', w', u, w]
        have he1 : (fun i : Fin 6 => ![u, w, t, v, t', w'] (finRot1 5 i)) = ![w, t, v, t', w', u] := by funext i; fin_cases i <;> rfl
        have he2 : (fun i : Fin 6 => ![w, t, v, t', w', u] (finRot1 5 i)) = ![t, v, t', w', u, w] := by funext i; fin_cases i <;> rfl
        have he3 : (fun i : Fin 6 => ![t, v, t', w', u, w] (finRot1 5 i)) = ![v, t', w', u, w, t] := by funext i; fin_cases i <;> rfl
        rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
        exact h3.trans (h2.trans h1)
      let e : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ≃
          (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) :=
        { toFun := fun ⟨w, t, t', w'⟩ => ⟨t', w', w, t⟩
          invFun := fun ⟨t', w', w, t⟩ => ⟨w, t, t', w'⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      calc ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ ξ.toSub.val v w' t' u) *
              cellDressedTensor hl hJ ξ.toSub.val v w t u * geodesicWordMeanFlatProb p m ![v, w, t, u, t', w']
          = ∑ q : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
              star (cellDressedTensor hl hJ ξ.toSub.val v q.2.2.2 q.2.2.1 u) *
              cellDressedTensor hl hJ ξ.toSub.val v q.1 q.2.1 u *
              geodesicWordMeanFlatProb p m ![v, q.1, q.2.1, u, q.2.2.1, q.2.2.2] := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ q : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
              star (cellDressedTensor hl hJ ξ.toSub.val v (e q).2.2.2 (e q).2.2.1 u) *
              cellDressedTensor hl hJ ξ.toSub.val v (e q).1 (e q).2.1 u *
              geodesicWordMeanFlatProb p m ![v, (e q).1, (e q).2.1, u, (e q).2.2.1, (e q).2.2.2] :=
            (e.sum_comp _).symm
        _ = ∑ q : (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
              star (cellDressedTensor hl hJ ξ.toSub.val u q.2.2.2 q.2.2.1 v) *
              cellDressedTensor hl hJ ξ.toSub.val u q.1 q.2.1 v *
              geodesicWordMeanFlatProb p m ![u, q.1, q.2.1, v, q.2.2.1, q.2.2.2] := by
            refine Finset.sum_congr rfl fun ⟨w, t, t', w'⟩ _ => ?_
            dsimp only [e, Equiv.coe_fn_mk]
            rw [← cellDressedTensor_star_rev hl hJ ξ.toSub.property u w t v,
              ← cellDressedTensor_star_rev hl hJ ξ.toSub.property u w' t' v, star_star, hrot3 w t t' w']; ring
        _ = _ := by simp only [Fintype.sum_prod_type]
    · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
  dsimp only [flatGammaSymm, LinearMap.coe_mk, AddHom.coe_mk]; rw [hraw]

theorem symC_flat_swap {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (u v : Fin J₀ × Fin J) (ξ : HsHead s h) :
    symC (flatSymData hl (s := s) (h := h) hJ p m) v u ξ ξ =
      symC (flatSymData hl (s := s) (h := h) hJ p m) u v ξ ξ := by
  dsimp only [symC, flatSymData, LinearMap.coe_mk, AddHom.coe_mk]
  rw [flatGammaSymm_swap hl hJ₀ hJ p m hm_cyc hm_rev u v ξ,
    flatA_swap hl hJ₀ hJ p m hm_cyc hm_rev u v ξ, star_star, mul_comm]

/-- Edge auxiliary index type (`false` = bare edge `PUnit`, `true` = cubic edge `(w, t)`). -/
def EdgeAux (b : Bool) (J₀ J : ℕ) : Type :=
  if b then (Fin J₀ × Fin J) × (Fin J₀ × Fin J) else PUnit

instance (b : Bool) (J₀ J : ℕ) : Fintype (EdgeAux b J₀ J) := by
  unfold EdgeAux; split_ifs <;> infer_instance

/-- Pure-cell word segment emitted by an edge starting at cell `u`. -/
def edgeFactorList {J₀ J : ℕ} (b : Bool) (u : Fin J₀ × Fin J) :
    EdgeAux b J₀ J → List (WordFactor J₀ J) :=
  match b with
  | false => fun _ => [.joint u]
  | true => fun wt => [.joint u, .joint wt.1, .joint wt.2]

theorem edgeFactorList_length {J₀ J : ℕ} (b : Bool) (u : Fin J₀ × Fin J) (aux : EdgeAux b J₀ J) :
    (edgeFactorList b u aux).length = if b then 3 else 1 := by
  cases b <;> rfl

/-- Scalar weight carried by a single edge from `u` to `v`. -/
def edgeFactorWeight {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (b : Bool) (c : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (ζ : HeadIdx4 h → ℂ)
    (u v : Fin J₀ × Fin J) : EdgeAux b J₀ J → ℂ :=
  match b with
  | false => fun _ => c u v
  | true => fun wt => 4 * c u v * cellDressedTensor hl hJ ζ u wt.1 wt.2 v

/-- Single term in a linear combination of edge matrices. -/
structure FlatEdgeSpec (J₀ J h : ℕ) where
  b : Bool
  c : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ
  ζ : HeadIdx4 h → ℂ

/-- Value-level 2-term edge list `M₀(ξ) = α(ξ) ⊙ Y + β(ξ) ⊙ Z_ξ`. -/
def symEdges0 {J₀ J s h : ℕ} (sd : SymData J₀ J s h) (ξ : HsHead s h) : List (FlatEdgeSpec J₀ J h) :=
  [ ⟨false, symAlpha sd ξ, 0⟩,
    ⟨true, symBeta sd ξ, ξ.toSub.val⟩ ]

/-- Length of an edge segment (`1` for `false`, `3` for `true`) and 4-edge cyclic word length minus 1. -/
def lenB (b : Bool) : ℕ := if b then 3 else 1
def fourEdgeLen (b₁ b₂ b₃ b₄ : Bool) : ℕ := lenB b₄ + lenB b₃ + lenB b₂ + lenB b₁ - 1

theorem fourEdgeLen_succ (b₁ b₂ b₃ b₄ : Bool) :
    fourEdgeLen b₁ b₂ b₃ b₄ + 1 = lenB b₄ + lenB b₃ + lenB b₂ + lenB b₁ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> rfl

/-- The four outer corner indices `c0 < c1 < c2 < c3` in `Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1)`. -/
def corner0 (b₁ b₂ b₃ b₄ : Bool) : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) :=
  ⟨0, by rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩
def corner1 (b₁ b₂ b₃ b₄ : Bool) : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) :=
  ⟨lenB b₄, by rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩
def corner2 (b₁ b₂ b₃ b₄ : Bool) : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) :=
  ⟨lenB b₄ + lenB b₃, by rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩
def corner3 (b₁ b₂ b₃ b₄ : Bool) : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) :=
  ⟨lenB b₄ + lenB b₃ + lenB b₂, by rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩

/-- Opposite-corner Kreweras cuts `OppCut02`, `OppCut13`, their complement `NoOppCut`, and `DistinctCorners`. -/
def OppCut02 (b₁ b₂ b₃ b₄ : Bool) (T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)) : Prop :=
  SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner2 b₁ b₂ b₃ b₄)
def OppCut13 (b₁ b₂ b₃ b₄ : Bool) (T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)) : Prop :=
  SameKreweras T (corner1 b₁ b₂ b₃ b₄) (corner3 b₁ b₂ b₃ b₄)
def NoOppCut (b₁ b₂ b₃ b₄ : Bool) (T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)) : Prop :=
  ¬ OppCut02 b₁ b₂ b₃ b₄ T ∧ ¬ OppCut13 b₁ b₂ b₃ b₄ T
def DistinctCorners (b₁ b₂ b₃ b₄ : Bool) (T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)) : Prop :=
  ¬ SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner1 b₁ b₂ b₃ b₄) ∧
  ¬ SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner2 b₁ b₂ b₃ b₄) ∧
  ¬ SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner3 b₁ b₂ b₃ b₄) ∧
  ¬ SameKreweras T (corner1 b₁ b₂ b₃ b₄) (corner2 b₁ b₂ b₃ b₄) ∧
  ¬ SameKreweras T (corner1 b₁ b₂ b₃ b₄) (corner3 b₁ b₂ b₃ b₄) ∧
  ¬ SameKreweras T (corner2 b₁ b₂ b₃ b₄) (corner3 b₁ b₂ b₃ b₄)

/-- Exact 4-edge cell-label vector for `(b₄, b₃, b₂, b₁)`. -/
def fourEdgeWord {J₀ J : ℕ} (hJ : 0 < J) (b₁ b₂ b₃ b₄ : Bool)
    (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J)
    (aux₁ : EdgeAux b₁ J₀ J) (aux₂ : EdgeAux b₂ J₀ J)
    (aux₃ : EdgeAux b₃ J₀ J) (aux₄ : EdgeAux b₄ J₀ J) :
    Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Fin J₀ × Fin J :=
  let L := edgeFactorList b₄ u₀ aux₄ ++ edgeFactorList b₃ u₃ aux₃ ++
           edgeFactorList b₂ u₂ aux₂ ++ edgeFactorList b₁ u₁ aux₁
  have hlen : L.length = fourEdgeLen b₁ b₂ b₃ b₄ + 1 := by
    simp only [L, List.length_append, edgeFactorList_length, fourEdgeLen_succ, lenB]
  fun i => match L.get (i.cast hlen.symm) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)

theorem fourEdgeWord_corners {J₀ J : ℕ} (hJ : 0 < J) (b₁ b₂ b₃ b₄ : Bool)
    (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J)
    (aux₁ : EdgeAux b₁ J₀ J) (aux₂ : EdgeAux b₂ J₀ J)
    (aux₃ : EdgeAux b₃ J₀ J) (aux₄ : EdgeAux b₄ J₀ J) :
    fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ (corner0 b₁ b₂ b₃ b₄) = u₀ ∧
    fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ (corner1 b₁ b₂ b₃ b₄) = u₃ ∧
    fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ (corner2 b₁ b₂ b₃ b₄) = u₂ ∧
    fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ (corner3 b₁ b₂ b₃ b₄) = u₁ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Predicate-restricted elementary 4-edge flat contraction and 4-list sum. -/
def elemFlatFourCycleCoordPred {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (Pred : ∀ b₁ b₂ b₃ b₄ : Bool, RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Prop)
    (b₁ b₂ b₃ b₄ : Bool)
    (c₁ c₂ c₃ c₄ : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
    (ζ₁ ζ₂ ζ₃ ζ₄ : HeadIdx4 h → ℂ) (idx : HeadIdx4 h) : ℂ :=
  ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
    cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
    ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ aux₄ *
    ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ aux₃ *
    ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ aux₂ *
    ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ aux₁ *
      geodesicWordMeanFlatProbPred p m (Pred b₁ b₂ b₃ b₄)
        (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄)

def evalFlatCoord4Pred {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (Pred : ∀ b₁ b₂ b₃ b₄ : Bool, RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Prop)
    (L₁ L₂ L₃ L₄ : List (FlatEdgeSpec J₀ J h)) (idx : HeadIdx4 h) : ℂ :=
  (L₁.map fun e₁ => (L₂.map fun e₂ => (L₃.map fun e₃ => (L₄.map fun e₄ =>
    elemFlatFourCycleCoordPred hl hJ p m Pred
      e₁.b e₂.b e₃.b e₄.b e₁.c e₂.c e₃.c e₄.c e₁.ζ e₂.ζ e₃.ζ e₄.ζ idx).sum).sum).sum).sum

def evalFlatObs4Pred {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (Pred : ∀ b₁ b₂ b₃ b₄ : Bool, RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Prop)
    (L₁ L₂ L₃ L₄ : List (FlatEdgeSpec J₀ J h)) : HsHead s h :=
  (HsHead.toSubEquiv s h).symm
    ⟨hermCyclicProj h (evalFlatCoord4Pred hl hJ p m Pred L₁ L₂ L₃ L₄), hermCyclicProj_mem h _⟩

/-- Full flat-`κ₂` geodesic 4-cycle observable `modelFourCycleFlat` and its `DistinctCorners` part. -/
def modelFourCycleFlat {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (ξ : HsHead s h) : HsHead s h :=
  let E0 := symEdges0 (flatSymData hl (s := s) (h := h) hJ p m) ξ
  evalFlatObs4Pred hl hJ p m (fun _ _ _ _ _ => True) E0 E0 E0 E0

def modelFourCycleFlatDistinct {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (ξ : HsHead s h) : HsHead s h :=
  let E0 := symEdges0 (flatSymData hl (s := s) (h := h) hJ p m) ξ
  evalFlatObs4Pred hl hJ p m DistinctCorners E0 E0 E0 E0

/-- 2-edge flat geodesic sum around `(u → v → u)`. -/
def twoEdgeFlatSum {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (L₁ L₂ : List (FlatEdgeSpec J₀ J h)) (u v : Fin J₀ × Fin J) : ℂ :=
  (L₁.map fun e₁ => (L₂.map fun e₂ =>
    ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u v aux₁ *
    ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ v u aux₂ *
      (let L := edgeFactorList e₁.b u aux₁ ++ edgeFactorList e₂.b v aux₂
       have hpos : 0 < L.length := by
         simp only [L, List.length_append, edgeFactorList_length]; cases e₁.b <;> cases e₂.b <;> decide
       geodesicWordMeanFlatProb p m (fun i : Fin (L.length - 1 + 1) =>
         match L.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))).sum).sum

/-- **Exact 2-Edge Flat Pair Cancellation:** `twoEdgeFlatSum (E0 ξ) (E0 ξ) u v` is identically
independent of `ξ` (equal to `geodesicWordMeanFlatProb p m ![u, v]`). -/
theorem twoEdgeFlatSum_eq_const {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (u v : Fin J₀ × Fin J) (ξ : HsHead s h)
    (hpos : 0 < 1 + symC (flatSymData hl (s := s) (h := h) hJ p m) u v ξ ξ) :
    let sd := flatSymData hl (s := s) (h := h) hJ p m
    twoEdgeFlatSum hl hJ p m (symEdges0 sd ξ) (symEdges0 sd ξ) u v =
      geodesicWordMeanFlatProb p m ![u, v] := by
  intro sd
  unfold twoEdgeFlatSum
  simp only [symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases hcond : u ≠ v ∧ 0 < p u ∧ 0 < p v
  · have hcond_vu : v ≠ u ∧ 0 < p v ∧ 0 < p u := ⟨hcond.1.symm, hcond.2.2, hcond.2.1⟩
    have hcf_blk : cactusBlockSet cactus2_full = {Finset.univ} := by
      ext C; simp only [Finset.mem_singleton]
      have hcard2 : (Finset.univ : Finset (Fin 2)).card = 2 := Fintype.card_fin 2
      have hidx2 : ∀ t : Fin (Finset.univ : Finset (Fin 2)).card,
          (outerIdx (Finset.univ : Finset (Fin 2)) t).val = t.val := fun t => by
        rw [outerIdx_eq_orderEmbOfFin, orderEmbOfFin_cast (Finset.univ : Finset (Fin 2)) rfl hcard2 hcard2 t]
        have hemb : ⇑((Finset.univ : Finset (Fin 2)).orderEmbOfFin hcard2) = id :=
          (Finset.orderEmbOfFin_unique hcard2 (fun _ => Finset.mem_univ _) strictMono_id).symm
        rw [hemb]; rfl
      constructor
      · intro hC; dsimp only [cactus2_full] at hC
        simp only [cactusBlockSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
        rcases hC with rfl | ⟨s, hs⟩
        · rfl
        · split_ifs at hs with hpos'
          · exfalso; unfold gapLen gapStart gapEnd at hpos'
            split_ifs at hpos' with hs1
            · rw [hidx2 s, hidx2 ⟨s.val + 1, hs1⟩] at hpos'; omega
            · rw [hidx2 s] at hpos'; omega
          · simp at hs
      · rintro rfl; exact Finset.mem_insert_self _ _
    have h2_eq : geodesicWordMeanFlatProb p m ![u, v] = ((p u : ℝ) : ℂ) * ((p v : ℝ) : ℂ) := by
      unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred; simp only [↓reduceIte]
      have huniq : ∀ T : RootedCactus 2, T ≠ cactus2_full → cumulantProdFlat J₀ m T (fun i => (![u, v] i).1) = 0 := by
        intro T hne; rw [cumulantProdFlat_eq_prod_blockSet]
        have hex1 : ∃ A ∈ cactusBlockSet T, A.card = 1 := by
          obtain ⟨A, hA, h0A⟩ := (cactusToNCPFun T).cover 0
          have hle : A.card ≤ 2 := by simpa using Finset.card_le_univ A
          have hge : 1 ≤ A.card := Finset.card_pos.mpr ⟨0, h0A⟩
          by_cases hc2 : A.card = 2
          · exfalso
            have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hc2)
            apply hne; apply (cactusToNCP 2).injective; ext B
            change B ∈ cactusBlockSet T ↔ B ∈ cactusBlockSet cactus2_full
            rw [hcf_blk, Finset.mem_singleton]
            constructor
            · intro hB; by_contra hBne
              obtain ⟨x, hx⟩ := (cactusToNCPFun T).nonempty B hB
              exact Finset.disjoint_left.mp ((cactusToNCPFun T).disjoint hB (hAu ▸ hA) hBne) hx (Finset.mem_univ x)
            · rintro rfl; exact hAu ▸ hA
          · exact ⟨A, hA, by omega⟩
        obtain ⟨A, hA, hc1⟩ := hex1
        have hm1_eq : ∀ {r : ℕ}, r = 1 → ∀ v : Fin r → Fin J₀, normCumulantArray J₀ m r v = 0 :=
          fun hr v => by subst hr; exact hm1 v
        exact Finset.prod_eq_zero hA (by unfold blockCumulantFlat; rw [if_neg (by omega)]; exact hm1_eq hc1 _)
      rw [Finset.sum_eq_single cactus2_full (fun T _ hne => by rw [huniq T hne, zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)]
      have hcf_cum : cumulantProdFlat J₀ m cactus2_full (fun i => (![u, v] i).1) = 1 := by
        rw [cumulantProdFlat_eq_prod_blockSet, hcf_blk, Finset.prod_singleton]; unfold blockCumulantFlat; simp
      have hcf_krew : ((krewerasBlocks cactus2_full).map fun B => krewerasBlockWeight p ![u, v] B).prod =
          ((p u : ℝ) : ℂ) * ((p v : ℝ) : ℂ) := by
        simp [krewerasBlocks, krewerasBlocksCore_cactus2_full, rightSpineSet_cactus2_full,
          krewerasBlockWeight_const_eq p ![u, v] 1 (Finset.mem_singleton_self 1),
          krewerasBlockWeight_const_eq p ![u, v] 0 (Finset.mem_singleton_self 0), mul_comm]
      rw [hcf_cum, one_mul, hcf_krew]
    have hpuv_ne : ((p u * p v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hcond.2.1 hcond.2.2).ne'
    have hpu_pv : ((p u : ℝ) : ℂ) * ((p v : ℝ) : ℂ) = ((p u * p v : ℝ) : ℂ) := by push_cast; rfl
    have hT00 : (∑ aux₁ : EdgeAux false J₀ J, edgeFactorWeight hl (h := h) hJ false (symAlpha sd ξ) 0 u v aux₁ *
        ∑ aux₂ : EdgeAux false J₀ J, edgeFactorWeight hl (h := h) hJ false (symAlpha sd ξ) 0 v u aux₂ *
          geodesicWordMeanFlatProb p m ![u, v]) =
        symAlpha sd ξ u v * symAlpha sd ξ v u * ((p u * p v : ℝ) : ℂ) := by
      change (∑ _ : PUnit, symAlpha sd ξ u v * ∑ _ : PUnit, symAlpha sd ξ v u * geodesicWordMeanFlatProb p m ![u, v]) = _
      simp only [Fintype.sum_unique, h2_eq, hpu_pv]; ring
    have hT01 : (∑ aux₁ : EdgeAux false J₀ J, edgeFactorWeight hl (h := h) hJ false (symAlpha sd ξ) 0 u v aux₁ *
        ∑ aux₂ : EdgeAux true J₀ J, edgeFactorWeight hl hJ true (symBeta sd ξ) ξ.toSub.val v u aux₂ *
          geodesicWordMeanFlatProb p m ![u, v, aux₂.1, aux₂.2]) =
        symAlpha sd ξ u v * symBeta sd ξ v u * (((p u * p v : ℝ) : ℂ) * flatA hl hJ p m v u ξ) := by
      change (∑ _ : PUnit, symAlpha sd ξ u v *
          ∑ aux₂ : (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
            (4 * symBeta sd ξ v u * cellDressedTensor hl hJ ξ.toSub.val v aux₂.1 aux₂.2 u) *
              geodesicWordMeanFlatProb p m ![u, v, aux₂.1, aux₂.2]) = _
      rw [Fintype.sum_unique]
      have hflat : (((p u * p v : ℝ) : ℂ) * flatA hl hJ p m v u ξ) =
          4 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
            cellDressedTensor hl hJ ξ.toSub.val v w t u * geodesicWordMeanFlatProb p m ![v, w, t, u] := by
        dsimp only [flatA, LinearMap.coe_mk, AddHom.coe_mk]; rw [if_pos hcond_vu]
        have hrew : ((p v * p u : ℝ) : ℂ) = ((p u * p v : ℝ) : ℂ) := by push_cast; ring
        rw [hrew]; field_simp [hpuv_ne]
      rw [hflat, show symAlpha sd ξ u v * symBeta sd ξ v u *
          (4 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
            cellDressedTensor hl hJ ξ.toSub.val v w t u * geodesicWordMeanFlatProb p m ![v, w, t, u]) =
          symAlpha sd ξ u v * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
            symBeta sd ξ v u * (4 * (cellDressedTensor hl hJ ξ.toSub.val v w t u *
              geodesicWordMeanFlatProb p m ![v, w, t, u])) by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring]
      congr 1; rw [Fintype.sum_prod_type (α₁ := Fin J₀ × Fin J) (α₂ := Fin J₀ × Fin J)]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
      have hrot : geodesicWordMeanFlatProb p m ![u, v, w, t] = geodesicWordMeanFlatProb p m ![v, w, t, u] := by
        have h1 := geodesicWordMeanFlatProb_rot hJ₀ p m hm_cyc ![u, v, w, t]
        have he1 : (fun i : Fin 4 => ![u, v, w, t] (finRot1 3 i)) = ![v, w, t, u] := by funext i; fin_cases i <;> rfl
        rw [he1] at h1; exact h1.symm
      rw [hrot]; ring
    have hT10 : (∑ aux₁ : EdgeAux true J₀ J, edgeFactorWeight hl hJ true (symBeta sd ξ) ξ.toSub.val u v aux₁ *
        ∑ aux₂ : EdgeAux false J₀ J, edgeFactorWeight hl (h := h) hJ false (symAlpha sd ξ) 0 v u aux₂ *
          geodesicWordMeanFlatProb p m ![u, aux₁.1, aux₁.2, v]) =
        symBeta sd ξ u v * symAlpha sd ξ v u * (((p u * p v : ℝ) : ℂ) * flatA hl hJ p m u v ξ) := by
      change (∑ aux₁ : (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
          (4 * symBeta sd ξ u v * cellDressedTensor hl hJ ξ.toSub.val u aux₁.1 aux₁.2 v) *
          ∑ _ : PUnit, symAlpha sd ξ v u * geodesicWordMeanFlatProb p m ![u, aux₁.1, aux₁.2, v]) = _
      simp only [Fintype.sum_unique]
      have hflat : (((p u * p v : ℝ) : ℂ) * flatA hl hJ p m u v ξ) =
          4 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
            cellDressedTensor hl hJ ξ.toSub.val u w t v * geodesicWordMeanFlatProb p m ![u, w, t, v] := by
        dsimp only [flatA, LinearMap.coe_mk, AddHom.coe_mk]; rw [if_pos hcond]; field_simp [hpuv_ne]
      rw [hflat, Fintype.sum_prod_type (α₁ := Fin J₀ × Fin J) (α₂ := Fin J₀ × Fin J)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => by ring
    have hT11 : (∑ aux₁ : EdgeAux true J₀ J, edgeFactorWeight hl hJ true (symBeta sd ξ) ξ.toSub.val u v aux₁ *
        ∑ aux₂ : EdgeAux true J₀ J, edgeFactorWeight hl hJ true (symBeta sd ξ) ξ.toSub.val v u aux₂ *
          geodesicWordMeanFlatProb p m ![u, aux₁.1, aux₁.2, v, aux₂.1, aux₂.2]) =
        symBeta sd ξ u v * symBeta sd ξ v u * (((p u * p v : ℝ) : ℂ) * ((flatGammaSymm hl hJ p m u v ξ ξ : ℝ) : ℂ)) := by
      change (∑ aux₁ : (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
          (4 * symBeta sd ξ u v * cellDressedTensor hl hJ ξ.toSub.val u aux₁.1 aux₁.2 v) *
          ∑ aux₂ : (Fin J₀ × Fin J) × (Fin J₀ × Fin J),
            (4 * symBeta sd ξ v u * cellDressedTensor hl hJ ξ.toSub.val v aux₂.1 aux₂.2 u) *
            geodesicWordMeanFlatProb p m ![u, aux₁.1, aux₁.2, v, aux₂.1, aux₂.2]) = _
      rw [← flatGammaRaw_diag_eq_symm hl hJ₀ hJ p m hm_cyc hm_rev u v ξ]
      have hflat : (((p u * p v : ℝ) : ℂ) * flatGammaRaw hl hJ p m ξ.toSub.val ξ.toSub.val u v) =
          16 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
            star (cellDressedTensor hl hJ ξ.toSub.val u w' t' v) * cellDressedTensor hl hJ ξ.toSub.val u w t v *
            geodesicWordMeanFlatProb p m ![u, w, t, v, t', w'] := by
        unfold flatGammaRaw; rw [if_pos hcond]; field_simp [hpuv_ne]
      rw [hflat, Fintype.sum_prod_type (α₁ := Fin J₀ × Fin J) (α₂ := Fin J₀ × Fin J)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type (α₁ := Fin J₀ × Fin J) (α₂ := Fin J₀ × Fin J)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => ?_
      rw [cellDressedTensor_star_rev hl hJ ξ.toSub.property u w' t' v]; ring
    have h00_v : ∀ (aux₁ : EdgeAux false J₀ J) (aux₂ : EdgeAux false J₀ J),
        (fun i : Fin ((edgeFactorList false u aux₁ ++ edgeFactorList false v aux₂).length - 1 + 1) =>
          match (edgeFactorList false u aux₁ ++ edgeFactorList false v aux₂).get (i.cast (by simp [edgeFactorList])) with
          | .joint z => z | .old α => (α, ⟨0, hJ⟩)) = ![u, v] := fun _ _ => by funext i; fin_cases i <;> rfl
    have h01_v : ∀ (aux₁ : EdgeAux false J₀ J) (aux₂ : EdgeAux true J₀ J),
        (fun i : Fin ((edgeFactorList false u aux₁ ++ edgeFactorList true v aux₂).length - 1 + 1) =>
          match (edgeFactorList false u aux₁ ++ edgeFactorList true v aux₂).get (i.cast (by simp [edgeFactorList])) with
          | .joint z => z | .old α => (α, ⟨0, hJ⟩)) = ![u, v, aux₂.1, aux₂.2] := fun _ _ => by funext i; fin_cases i <;> rfl
    have h10_v : ∀ (aux₁ : EdgeAux true J₀ J) (aux₂ : EdgeAux false J₀ J),
        (fun i : Fin ((edgeFactorList true u aux₁ ++ edgeFactorList false v aux₂).length - 1 + 1) =>
          match (edgeFactorList true u aux₁ ++ edgeFactorList false v aux₂).get (i.cast (by simp [edgeFactorList])) with
          | .joint z => z | .old α => (α, ⟨0, hJ⟩)) = ![u, aux₁.1, aux₁.2, v] := fun _ _ => by funext i; fin_cases i <;> rfl
    have h11_v : ∀ (aux₁ : EdgeAux true J₀ J) (aux₂ : EdgeAux true J₀ J),
        (fun i : Fin ((edgeFactorList true u aux₁ ++ edgeFactorList true v aux₂).length - 1 + 1) =>
          match (edgeFactorList true u aux₁ ++ edgeFactorList true v aux₂).get (i.cast (by simp [edgeFactorList])) with
          | .joint z => z | .old α => (α, ⟨0, hJ⟩)) = ![u, aux₁.1, aux₁.2, v, aux₂.1, aux₂.2] := fun _ _ => by funext i; fin_cases i <;> rfl
    simp_rw [h00_v, h01_v, h10_v, h11_v]
    rw [hT00, hT01, hT10, hT11, h2_eq, hpu_pv]
    have hg_eq : symInvSqrt sd v u ξ = symInvSqrt sd u v ξ := by
      unfold symInvSqrt; rw [symC_flat_swap hl hJ₀ hJ p m hm_cyc hm_rev u v ξ]
    have hα_uv : symAlpha sd ξ u v = ((symInvSqrt sd u v ξ : ℝ) : ℂ) * (1 - flatA hl hJ p m u v ξ) := by
      unfold symAlpha; dsimp only [sd, flatSymData]; rw [if_pos hcond]
    have hα_vu : symAlpha sd ξ v u = ((symInvSqrt sd u v ξ : ℝ) : ℂ) * (1 - flatA hl hJ p m v u ξ) := by
      unfold symAlpha; dsimp only [sd, flatSymData]; rw [if_pos hcond_vu]; exact congrArg (· * _) (congrArg Complex.ofReal hg_eq)
    have hβ_uv : symBeta sd ξ u v = ((symInvSqrt sd u v ξ : ℝ) : ℂ) := by
      unfold symBeta; dsimp only [sd, flatSymData]; rw [if_pos hcond]
    have hβ_vu : symBeta sd ξ v u = ((symInvSqrt sd u v ξ : ℝ) : ℂ) := by
      unfold symBeta; dsimp only [sd, flatSymData]; rw [if_pos hcond_vu]; exact congrArg Complex.ofReal hg_eq
    rw [hα_uv, hα_vu, hβ_uv, hβ_vu]
    have hA_prod : flatA hl hJ p m u v ξ * flatA hl hJ p m v u ξ =
        (((star (flatA hl hJ p m u v ξ) * flatA hl hJ p m u v ξ).re : ℝ) : ℂ) := by
      rw [flatA_swap hl hJ₀ hJ p m hm_cyc hm_rev u v ξ, mul_comm]
      have hre : ((star (flatA hl hJ p m u v ξ) * flatA hl hJ p m u v ξ).re : ℂ) =
          star (flatA hl hJ p m u v ξ) * flatA hl hJ p m u v ξ := by
        apply Complex.ext
        · simp
        · simp [Complex.star_def, Complex.mul_im]; ring
      exact hre.symm
    have hg_sq : ((symInvSqrt sd u v ξ : ℝ) : ℂ) ^ 2 *
        ((1 + (flatGammaSymm hl hJ p m u v ξ ξ : ℝ) -
          (star (flatA hl hJ p m u v ξ) * flatA hl hJ p m u v ξ).re : ℝ) : ℂ) = 1 := by
      have hreal : symInvSqrt sd u v ξ ^ 2 * (1 + symC sd u v ξ ξ) = 1 := by
        unfold symInvSqrt; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hC : 1 + symC sd u v ξ ξ = 1 + flatGammaSymm hl hJ p m u v ξ ξ -
          (star (flatA hl hJ p m u v ξ) * flatA hl hJ p m u v ξ).re := by
        dsimp only [symC, sd, flatSymData, LinearMap.coe_mk, AddHom.coe_mk]; ring
      rw [← hC]; exact_mod_cast hreal
    have halg : (((symInvSqrt sd u v ξ : ℝ) : ℂ) * (1 - flatA hl hJ p m u v ξ) *
            (((symInvSqrt sd u v ξ : ℝ) : ℂ) * (1 - flatA hl hJ p m v u ξ)) * ((p u * p v : ℝ) : ℂ) +
          ((symInvSqrt sd u v ξ : ℝ) : ℂ) * (1 - flatA hl hJ p m u v ξ) *
            ((symInvSqrt sd u v ξ : ℝ) : ℂ) * (((p u * p v : ℝ) : ℂ) * flatA hl hJ p m v u ξ)) +
          (((symInvSqrt sd u v ξ : ℝ) : ℂ) * (((symInvSqrt sd u v ξ : ℝ) : ℂ) * (1 - flatA hl hJ p m v u ξ)) *
            (((p u * p v : ℝ) : ℂ) * flatA hl hJ p m u v ξ) +
          ((symInvSqrt sd u v ξ : ℝ) : ℂ) * ((symInvSqrt sd u v ξ : ℝ) : ℂ) *
            (((p u * p v : ℝ) : ℂ) * ((flatGammaSymm hl hJ p m u v ξ ξ : ℝ) : ℂ))) =
        (((symInvSqrt sd u v ξ : ℝ) : ℂ) ^ 2 *
          (1 + ((flatGammaSymm hl hJ p m u v ξ ξ : ℝ) : ℂ) - flatA hl hJ p m u v ξ * flatA hl hJ p m v u ξ)) *
          ((p u * p v : ℝ) : ℂ) := by ring
    rw [halg, hA_prod]
    have hcast : (1 : ℂ) + ((flatGammaSymm hl hJ p m u v ξ ξ : ℝ) : ℂ) -
        (((star (flatA hl hJ p m u v ξ) * flatA hl hJ p m u v ξ).re : ℝ) : ℂ) =
        ((1 + (flatGammaSymm hl hJ p m u v ξ ξ : ℝ) -
          (star (flatA hl hJ p m u v ξ) * flatA hl hJ p m u v ξ).re : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, hg_sq, one_mul]
  · have hcond_vu : ¬ (v ≠ u ∧ 0 < p v ∧ 0 < p u) := fun h => hcond ⟨h.1.symm, h.2.2, h.2.1⟩
    have hα_uv : symAlpha sd ξ u v = 1 := by unfold symAlpha; dsimp only [sd, flatSymData]; rw [if_neg hcond]
    have hα_vu : symAlpha sd ξ v u = 1 := by unfold symAlpha; dsimp only [sd, flatSymData]; rw [if_neg hcond_vu]
    have hβ_uv : symBeta sd ξ u v = 0 := by unfold symBeta; dsimp only [sd, flatSymData]; rw [if_neg hcond]
    have hβ_vu : symBeta sd ξ v u = 0 := by unfold symBeta; dsimp only [sd, flatSymData]; rw [if_neg hcond_vu]
    have h00_v : ∀ (aux₁ : EdgeAux false J₀ J) (aux₂ : EdgeAux false J₀ J),
        (fun i : Fin ((edgeFactorList false u aux₁ ++ edgeFactorList false v aux₂).length - 1 + 1) =>
          match (edgeFactorList false u aux₁ ++ edgeFactorList false v aux₂).get (i.cast (by simp [edgeFactorList])) with
          | .joint z => z | .old α => (α, ⟨0, hJ⟩)) = ![u, v] := fun _ _ => by funext i; fin_cases i <;> rfl
    simp_rw [h00_v]
    dsimp only [EdgeAux]
    simp [edgeFactorWeight, hα_uv, hα_vu, hβ_uv, hβ_vu]

private theorem geodesicWordMeanFlatProbPred_cutZero_factor {k₁ k₂ J₀ J : ℕ}
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (xs : Fin ((k₁ + 1) + (k₂ + 1)) → Fin J₀ × Fin J)
    (hxs_eq : xs ⟨k₁ + 1, by omega⟩ = xs ⟨0, by omega⟩)
    (hp0 : p (xs ⟨0, by omega⟩) ≠ 0) :
    geodesicWordMeanFlatProbPred p m
      (fun T : RootedCactus ((k₁ + 1 + k₂) + 1) => SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩) xs =
    (((p (xs ⟨0, by omega⟩) : ℝ) : ℂ))⁻¹ *
      geodesicWordMeanFlatProb p m (fun i : Fin (k₁ + 1) => xs (Fin.castAdd (k₂ + 1) i)) *
      geodesicWordMeanFlatProb p m (fun i : Fin (k₂ + 1) => xs (Fin.natAdd (k₁ + 1) i)) := by
  have hp0c : ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
  suffices hmul : geodesicWordMeanFlatProbPred p m
      (fun T : RootedCactus ((k₁ + 1 + k₂) + 1) => SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩) xs *
      ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ) =
      geodesicWordMeanFlatProb p m (fun i : Fin (k₁ + 1) => xs (Fin.castAdd (k₂ + 1) i)) *
      geodesicWordMeanFlatProb p m (fun i : Fin (k₂ + 1) => xs (Fin.natAdd (k₁ + 1) i)) by
    calc _ = (geodesicWordMeanFlatProbPred p m _ xs * ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)) *
              (((p (xs ⟨0, by omega⟩) : ℝ) : ℂ))⁻¹ := by field_simp [hp0c]
      _ = _ := by rw [hmul]; ring
  unfold geodesicWordMeanFlatProb; unfold geodesicWordMeanFlatProbPred; simp only [↓reduceIte]
  rw [Finset.sum_mul, Finset.sum_mul_sum]
  let P : RootedCactus ((k₁ + 1 + k₂) + 1) → Prop :=
    fun T => ∃ B ∈ krewerasBlocks T, (⟨0, by omega⟩ : Fin ((k₁ + 1 + k₂) + 1)) ∈ B ∧ (⟨k₁.succ, by omega⟩ : Fin ((k₁ + 1 + k₂) + 1)) ∈ B
  have hsub : (∑ T : RootedCactus ((k₁ + 1 + k₂) + 1),
        (if SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩ then cumulantProdFlat J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod else 0) *
          ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)) =
      ∑ T : {T : RootedCactus (k₁.succ + k₂.succ) // ∃ B ∈ krewerasBlocks T, (⟨0, by omega⟩ : Fin (k₁.succ + k₂.succ)) ∈ B ∧ (⟨k₁.succ, by omega⟩ : Fin (k₁.succ + k₂.succ)) ∈ B},
        cumulantProdFlat J₀ m T.1 (fun i => (xs i).1) *
        (((krewerasBlocks T.1).map fun B => krewerasBlockWeight p xs B).prod *
          ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)) := by
    simp_rw [ite_mul, zero_mul]
    have hP_eq : ∀ T : RootedCactus ((k₁ + 1 + k₂) + 1),
        SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩ ↔ P T := fun _ => Iff.rfl
    simp_rw [hP_eq]
    rw [← Finset.sum_filter]
    trans ∑ T ∈ Finset.univ.filter P,
        cumulantProdFlat J₀ m T (fun i => (xs i).1) *
        (((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod *
          ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ))
    · refine Finset.sum_congr rfl fun T _ => by ring
    · exact Finset.sum_subtype (Finset.univ.filter P)
        (fun T => Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ T, h⟩⟩)
        (fun T => cumulantProdFlat J₀ m T (fun i => (xs i).1) *
          (((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod *
            ((p (xs ⟨0, by omega⟩) : ℝ) : ℂ)))
  refine hsub.trans ?_
  let e := krewerasCutZeroEquiv (Nat.succ_pos k₁) (Nat.succ_pos k₂)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₂ _ => ?_
  have hfac := krewerasCutZero_factor (Nat.succ_pos k₁) (Nat.succ_pos k₂) p m
    (e.symm (T₁, T₂)) (fun i => (xs i).1) xs hxs_eq
  have he1 : (e (e.symm (T₁, T₂))).1 = T₁ := by rw [e.apply_symm_apply]
  have he2 : (e (e.symm (T₁, T₂))).2 = T₂ := by rw [e.apply_symm_apply]
  dsimp only [e] at hfac he1 he2; rw [he1, he2] at hfac; rw [hfac.1, hfac.2]; ring

private theorem finRotPow_eq_mk {k : ℕ} (n : ℕ) (i : Fin (k + 1)) :
    finRotPow k n i = ⟨(i.val + n) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :=
  Fin.ext (finRotPow_val k n i)

private theorem fourEdgeWord_rot_b4 {J₀ J : ℕ} (hJ : 0 < J) (b₁ b₂ b₃ b₄ : Bool)
    (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J)
    (aux₁ : EdgeAux b₁ J₀ J) (aux₂ : EdgeAux b₂ J₀ J)
    (aux₃ : EdgeAux b₃ J₀ J) (aux₄ : EdgeAux b₄ J₀ J) :
    have hlen : fourEdgeLen b₄ b₁ b₂ b₃ + 1 = fourEdgeLen b₁ b₂ b₃ b₄ + 1 := by
      rw [fourEdgeLen_succ, fourEdgeLen_succ]; omega
    ∀ i : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
      fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄
        (finRotPow (fourEdgeLen b₁ b₂ b₃ b₄) (lenB b₄) i) =
      fourEdgeWord hJ b₄ b₁ b₂ b₃ u₃ u₀ u₁ u₂ aux₄ aux₁ aux₂ aux₃ (i.cast hlen.symm) := by
  intro hlen i
  rw [finRotPow_eq_mk]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> (fin_cases i <;> rfl)

theorem evalFlatCoord4Pred_oppCut02_eq_const {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (ξ : HsHead s h)
    (hpos : ∀ u v, 0 < 1 + symC (flatSymData hl (s := s) (h := h) hJ p m) u v ξ ξ)
    (idx : HeadIdx4 h) :
    let sd := flatSymData hl (s := s) (h := h) hJ p m
    let E0 := symEdges0 sd ξ
    evalFlatCoord4Pred hl hJ p m OppCut02 E0 E0 E0 E0 idx =
      ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
        if p u₀ = 0 then 0 else
          cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₀ u₃ *
          (((p u₀ : ℝ) : ℂ))⁻¹ *
          geodesicWordMeanFlatProb p m ![u₀, u₃] *
          geodesicWordMeanFlatProb p m ![u₀, u₁] := by
  intro sd E0
  have hpull : evalFlatCoord4Pred hl hJ p m OppCut02 E0 E0 E0 E0 idx =
      ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
        cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
        (E0.map fun e₁ => (E0.map fun e₂ => (E0.map fun e₃ => (E0.map fun e₄ =>
          ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₂ aux₃ *
          ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₂ u₁ aux₂ *
          ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₁ u₀ aux₁ *
            geodesicWordMeanFlatProbPred p m (OppCut02 e₁.b e₂.b e₃.b e₄.b)
              (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄)).sum).sum).sum).sum := by
    have hlist_sum4 : ∀ {α : Type} (l : List α)
        (g : α → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ),
        (l.map fun a => ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, g a u₀ u₁ u₂ u₃).sum =
          ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, (l.map fun a => g a u₀ u₁ u₂ u₃).sum := by
      intro α l g; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    unfold evalFlatCoord4Pred elemFlatFourCycleCoordPred
    simp_rw [hlist_sum4]
    refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
      Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ => ?_
    simp only [E0, symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  rw [hpull]; refine Finset.sum_congr rfl fun u₀ _ => ?_
  have hne_u2 : ∀ u₁ u₂ u₃ : Fin J₀ × Fin J, u₂ ≠ u₀ →
      cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
        (E0.map fun e₁ => (E0.map fun e₂ => (E0.map fun e₃ => (E0.map fun e₄ =>
          ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₂ aux₃ *
          ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₂ u₁ aux₂ *
          ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₁ u₀ aux₁ *
            geodesicWordMeanFlatProbPred p m (OppCut02 e₁.b e₂.b e₃.b e₄.b)
              (fourEdgeWord hJ e₁.b e₂.b e₃.b e₄.b u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄)).sum).sum).sum).sum = 0 := by
    intro u₁ u₂ u₃ hne
    have hzero : ∀ (b₁ b₂ b₃ b₄ : Bool) aux₁ aux₂ aux₃ aux₄,
        geodesicWordMeanFlatProbPred p m (OppCut02 b₁ b₂ b₃ b₄)
          (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) = 0 := fun b₁ b₂ b₃ b₄ a₁ a₂ a₃ a₄ => by
      unfold geodesicWordMeanFlatProbPred; refine Finset.sum_eq_zero fun T _ => ?_
      split_ifs with hcut
      · have hc := fourEdgeWord_corners hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄
        rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hcut (by rw [hc.1, hc.2.2.1]; exact hne.symm), mul_zero]
      · rfl
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]; simp [E0, symEdges0]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_eq_single u₀ (fun u₂ _ hne => Finset.sum_eq_zero fun u₃ _ => hne_u2 u₁ u₂ u₃ hne)
    (fun h => (h (Finset.mem_univ _)).elim)]
  refine Finset.sum_congr rfl fun u₃ _ => ?_
  by_cases hp0 : p u₀ = 0
  · rw [if_pos hp0]
    have hzero : ∀ (b₁ b₂ b₃ b₄ : Bool) aux₁ aux₂ aux₃ aux₄,
        geodesicWordMeanFlatProbPred p m (OppCut02 b₁ b₂ b₃ b₄)
          (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₀ u₃ aux₁ aux₂ aux₃ aux₄) = 0 := fun b₁ b₂ b₃ b₄ a₁ a₂ a₃ a₄ => by
      unfold geodesicWordMeanFlatProbPred; refine Finset.sum_eq_zero fun T _ => ?_
      split_ifs
      · have hc := (fourEdgeWord_corners hJ b₁ b₂ b₃ b₄ u₀ u₁ u₀ u₃ a₁ a₂ a₃ a₄).1
        rw [krewerasWeight_prod_eq_zero_of_p_zero p T _ (i := corner0 b₁ b₂ b₃ b₄) (by rw [hc, hp0]), mul_zero]
      · rfl
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]; simp [E0, symEdges0]
  · rw [if_neg hp0]
    have hfac_pt : ∀ (b₁ b₂ b₃ b₄ : Bool) aux₁ aux₂ aux₃ aux₄,
        geodesicWordMeanFlatProbPred p m (OppCut02 b₁ b₂ b₃ b₄)
          (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₀ u₃ aux₁ aux₂ aux₃ aux₄) =
        (((p u₀ : ℝ) : ℂ))⁻¹ *
        (let L12 := edgeFactorList b₄ u₀ aux₄ ++ edgeFactorList b₃ u₃ aux₃
         have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases b₄ <;> cases b₃ <;> decide
         geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
           match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
        (let L34 := edgeFactorList b₂ u₀ aux₂ ++ edgeFactorList b₁ u₁ aux₁
         have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases b₂ <;> cases b₁ <;> decide
         geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
           match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
      intro b₁ b₂ b₃ b₄ aux₁ aux₂ aux₃ aux₄
      let k₁ := lenB b₄ + lenB b₃ - 1
      let k₂ := lenB b₂ + lenB b₁ - 1
      have hk1 : k₁ + 1 = lenB b₄ + lenB b₃ := by dsimp only [k₁]; cases b₄ <;> cases b₃ <;> rfl
      have hk2 : k₂ + 1 = lenB b₂ + lenB b₁ := by dsimp only [k₂]; cases b₂ <;> cases b₁ <;> rfl
      have htot : (k₁ + 1) + (k₂ + 1) = fourEdgeLen b₁ b₂ b₃ b₄ + 1 := by rw [hk1, hk2, fourEdgeLen_succ]; omega
      let xs : Fin ((k₁ + 1) + (k₂ + 1)) → Fin J₀ × Fin J := fun i =>
        fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₀ u₃ aux₁ aux₂ aux₃ aux₄ (i.cast htot)
      have hc := fourEdgeWord_corners hJ b₁ b₂ b₃ b₄ u₀ u₁ u₀ u₃ aux₁ aux₂ aux₃ aux₄
      have hxs0 : xs ⟨0, by omega⟩ = u₀ := by
        have : (⟨0, by omega⟩ : Fin ((k₁ + 1) + (k₂ + 1))).cast htot = corner0 b₁ b₂ b₃ b₄ := Fin.ext rfl
        dsimp only [xs]; rw [this, hc.1]
      have hxs1 : xs ⟨k₁ + 1, by omega⟩ = u₀ := by
        have : (⟨k₁ + 1, by omega⟩ : Fin ((k₁ + 1) + (k₂ + 1))).cast htot = corner2 b₁ b₂ b₃ b₄ := Fin.ext hk1
        dsimp only [xs]; rw [this, hc.2.2.1]
      have hcf := geodesicWordMeanFlatProbPred_cutZero_factor (k₁ := k₁) (k₂ := k₂) p m xs (hxs1.trans hxs0.symm) (by rwa [hxs0])
      rw [hxs0] at hcf
      have hcast_pred : geodesicWordMeanFlatProbPred p m (OppCut02 b₁ b₂ b₃ b₄)
          (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₀ u₃ aux₁ aux₂ aux₃ aux₄) =
          geodesicWordMeanFlatProbPred p m (fun T : RootedCactus ((k₁ + 1 + k₂) + 1) => SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩) xs := by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> rfl
      rw [hcast_pred, hcf]
      have hL1 : geodesicWordMeanFlatProb p m (fun i : Fin (k₁ + 1) => xs (Fin.castAdd (k₂ + 1) i)) =
          (let L12 := edgeFactorList b₄ u₀ aux₄ ++ edgeFactorList b₃ u₃ aux₃
           have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases b₄ <;> cases b₃ <;> decide
           geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
             match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> (congr 1; funext i; fin_cases i <;> rfl)
      have hL2 : geodesicWordMeanFlatProb p m (fun i : Fin (k₂ + 1) => xs (Fin.natAdd (k₁ + 1) i)) =
          (let L34 := edgeFactorList b₂ u₀ aux₂ ++ edgeFactorList b₁ u₁ aux₁
           have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases b₂ <;> cases b₁ <;> decide
           geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
             match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> (congr 1; funext i; fin_cases i <;> rfl)
      rw [hL1, hL2]
    simp_rw [hfac_pt]
    have hfactor4 : (E0.map fun e₁ => (E0.map fun e₂ => (E0.map fun e₃ => (E0.map fun e₄ =>
          ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₀ aux₃ *
          ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₀ u₁ aux₂ *
          ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₁ u₀ aux₁ *
            ((((p u₀ : ℝ) : ℂ))⁻¹ *
              (let L12 := edgeFactorList e₄.b u₀ aux₄ ++ edgeFactorList e₃.b u₃ aux₃
               have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases e₄.b <;> cases e₃.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
                 match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
              (let L34 := edgeFactorList e₂.b u₀ aux₂ ++ edgeFactorList e₁.b u₁ aux₁
               have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases e₂.b <;> cases e₁.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
                 match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))))).sum).sum).sum).sum =
        (((p u₀ : ℝ) : ℂ))⁻¹ * twoEdgeFlatSum hl hJ p m E0 E0 u₀ u₃ * twoEdgeFlatSum hl hJ p m E0 E0 u₀ u₁ := by
      unfold twoEdgeFlatSum
      have hterm : ∀ (e₁ e₂ e₃ e₄ : FlatEdgeSpec J₀ J h),
          (∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
           ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₀ aux₃ *
           ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₀ u₁ aux₂ *
           ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₁ u₀ aux₁ *
            ((((p u₀ : ℝ) : ℂ))⁻¹ *
              (let L12 := edgeFactorList e₄.b u₀ aux₄ ++ edgeFactorList e₃.b u₃ aux₃
               have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases e₄.b <;> cases e₃.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
                 match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
              (let L34 := edgeFactorList e₂.b u₀ aux₂ ++ edgeFactorList e₁.b u₁ aux₁
               have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases e₂.b <;> cases e₁.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
                 match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))))) =
          (((p u₀ : ℝ) : ℂ))⁻¹ *
            (∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
             ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₀ aux₃ *
              (let L12 := edgeFactorList e₄.b u₀ aux₄ ++ edgeFactorList e₃.b u₃ aux₃
               have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases e₄.b <;> cases e₃.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
                 match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))) *
            (∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₀ u₁ aux₂ *
             ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₁ u₀ aux₁ *
              (let L34 := edgeFactorList e₂.b u₀ aux₂ ++ edgeFactorList e₁.b u₁ aux₁
               have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases e₂.b <;> cases e₁.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
                 match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))) := by
        intro e₁ e₂ e₃ e₄
        trans ∑ q : EdgeAux e₄.b J₀ J × EdgeAux e₃.b J₀ J × EdgeAux e₂.b J₀ J × EdgeAux e₁.b J₀ J,
            edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ q.1 *
            (edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₀ q.2.1 *
            (edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₀ u₁ q.2.2.1 *
            (edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₁ u₀ q.2.2.2 *
              ((((p u₀ : ℝ) : ℂ))⁻¹ *
                (let L12 := edgeFactorList e₄.b u₀ q.1 ++ edgeFactorList e₃.b u₃ q.2.1
                 have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases e₄.b <;> cases e₃.b <;> decide
                 geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
                   match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
                (let L34 := edgeFactorList e₂.b u₀ q.2.2.1 ++ edgeFactorList e₁.b u₁ q.2.2.2
                 have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases e₂.b <;> cases e₁.b <;> decide
                 geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
                   match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))))))
        · simp only [Fintype.sum_prod_type, Finset.mul_sum]
        · symm
          simp only [Fintype.sum_prod_type]
          have hfac4 : ∀ (c : ℂ) {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
              (f₁ : α → ℂ) (f₂ : α → β → ℂ) (f₃ : γ → ℂ) (f₄ : γ → δ → ℂ),
              c * (∑ a : α, f₁ a * ∑ b : β, f₂ a b) * (∑ g : γ, f₃ g * ∑ d : δ, f₄ g d) =
              ∑ a : α, ∑ b : β, ∑ g : γ, ∑ d : δ, f₁ a * (f₂ a b * (f₃ g * (f₄ g d * c))) := by
            intro c α β γ δ _ _ _ _ f₁ f₂ f₃ f₄
            have h1 : ∀ a : α, f₁ a * ∑ b : β, f₂ a b = ∑ b : β, f₁ a * f₂ a b := fun a => Finset.mul_sum _ _ _
            have h2 : ∀ g : γ, f₃ g * ∑ d : δ, f₄ g d = ∑ d : δ, f₃ g * f₄ g d := fun g => Finset.mul_sum _ _ _
            simp_rw [h1, h2]
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          refine (hfac4 _ _ _ _ _).trans ?_
          refine Finset.sum_congr rfl fun a₄ _ => Finset.sum_congr rfl fun a₃ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
      simp_rw [hterm]
      simp only [E0, symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
    rw [hfactor4, twoEdgeFlatSum_eq_const hl hJ₀ hJ p m hm_cyc hm_rev hm1 u₀ u₃ ξ (hpos u₀ u₃),
      twoEdgeFlatSum_eq_const hl hJ₀ hJ p m hm_cyc hm_rev hm1 u₀ u₁ ξ (hpos u₀ u₁)]; ring

theorem evalFlatCoord4Pred_oppCut13_eq_const {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (ξ : HsHead s h)
    (hpos : ∀ u v, 0 < 1 + symC (flatSymData hl (s := s) (h := h) hJ p m) u v ξ ξ)
    (idx : HeadIdx4 h) :
    let sd := flatSymData hl (s := s) (h := h) hJ p m
    let E0 := symEdges0 sd ξ
    evalFlatCoord4Pred hl hJ p m OppCut13 E0 E0 E0 E0 idx =
      ∑ u₀ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
        if p u₃ = 0 then 0 else
          cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₃ u₂ u₃ *
          (((p u₃ : ℝ) : ℂ))⁻¹ *
          geodesicWordMeanFlatProb p m ![u₃, u₂] *
          geodesicWordMeanFlatProb p m ![u₃, u₀] := by
  intro sd E0
  have hrot_pred : ∀ (b₁ b₂ b₃ b₄ : Bool) (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J) aux₁ aux₂ aux₃ aux₄,
      geodesicWordMeanFlatProbPred p m (OppCut13 b₁ b₂ b₃ b₄)
        (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) =
      geodesicWordMeanFlatProbPred p m (OppCut02 b₄ b₁ b₂ b₃)
        (fourEdgeWord hJ b₄ b₁ b₂ b₃ u₃ u₀ u₁ u₂ aux₄ aux₁ aux₂ aux₃) := by
    intro b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄
    unfold geodesicWordMeanFlatProbPred
    let k := fourEdgeLen b₁ b₂ b₃ b₄; let n := lenB b₄
    rw [← (rotCactusPow k n).sum_comp]
    have hrot_inner : (∑ T : RootedCactus (k + 1),
          if OppCut13 b₁ b₂ b₃ b₄ (rotCactusPow k n T) then
            cumulantProdFlat J₀ m (rotCactusPow k n T) (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
            ((krewerasBlocks (rotCactusPow k n T)).map fun B =>
              krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod
          else 0) =
        ∑ T : RootedCactus (k + 1),
          if SameKreweras T ⟨0, by dsimp only [k]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩
              ⟨lenB b₃ + lenB b₂, by dsimp only [k]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩ then
            cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ (finRotPow k n i)).1) *
            ((krewerasBlocks T).map fun B =>
              krewerasBlockWeight p (fun i => fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ (finRotPow k n i)) B).prod
          else 0 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [cumulantProdFlat_rotCactusPow hJ₀ m hm_cyc n T, krewerasWeight_prod_rotCactusPow p n T]
      have hiff : OppCut13 b₁ b₂ b₃ b₄ (rotCactusPow k n T) ↔
          SameKreweras T ⟨0, by dsimp only [k]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩
            ⟨lenB b₃ + lenB b₂, by dsimp only [k]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩ := by
        unfold OppCut13
        have hc1 : corner1 b₁ b₂ b₃ b₄ = finRotPow k n ⟨0, by dsimp only [k]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩ := by
          apply Fin.ext; rw [finRotPow_val]; dsimp only [corner1, k, n]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
        have hc3 : corner3 b₁ b₂ b₃ b₄ = finRotPow k n ⟨lenB b₃ + lenB b₂, by dsimp only [k]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩ := by
          apply Fin.ext; rw [finRotPow_val]; dsimp only [corner3, k, n]; rw [fourEdgeLen_succ]; cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
        rw [hc1, hc3]; exact sameKreweras_rotCactusPow_iff n T _ _
      simp only [hiff]
    rw [hrot_inner]
    have hword := fourEdgeWord_rot_b4 hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
      (refine Finset.sum_congr rfl fun T _ => ?_;
       have hw : (fun i => fourEdgeWord hJ _ _ _ _ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ (finRotPow _ _ i)) =
           fourEdgeWord hJ _ _ _ _ u₃ u₀ u₁ u₂ aux₄ aux₁ aux₂ aux₃ := funext fun i => hword i;
       have hw1 : (fun i => (fourEdgeWord hJ _ _ _ _ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ (finRotPow _ _ i)).1) =
           (fun i => (fourEdgeWord hJ _ _ _ _ u₃ u₀ u₁ u₂ aux₄ aux₁ aux₂ aux₃ i).1) :=
         funext fun i => congrArg Prod.fst (hword i);
       rw [hw, hw1]; rfl)
  have hpull : evalFlatCoord4Pred hl hJ p m OppCut13 E0 E0 E0 E0 idx =
      ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
        cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
        (E0.map fun e₁ => (E0.map fun e₂ => (E0.map fun e₃ => (E0.map fun e₄ =>
          ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₂ aux₃ *
          ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₂ u₁ aux₂ *
          ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₁ u₀ aux₁ *
            geodesicWordMeanFlatProbPred p m (OppCut02 e₄.b e₁.b e₂.b e₃.b)
              (fourEdgeWord hJ e₄.b e₁.b e₂.b e₃.b u₃ u₀ u₁ u₂ aux₄ aux₁ aux₂ aux₃)).sum).sum).sum).sum := by
    have hlist_sum4 : ∀ {α : Type} (l : List α)
        (g : α → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ),
        (l.map fun a => ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, g a u₀ u₁ u₂ u₃).sum =
          ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, (l.map fun a => g a u₀ u₁ u₂ u₃).sum := by
      intro α l g; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    unfold evalFlatCoord4Pred elemFlatFourCycleCoordPred
    simp_rw [hlist_sum4]
    refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
      Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ => ?_
    simp_rw [hrot_pred]
    simp only [E0, symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  rw [hpull]; refine Finset.sum_congr rfl fun u₀ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₃ _ => ?_
  have hne_u1 : ∀ u₁ : Fin J₀ × Fin J, u₁ ≠ u₃ →
      cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
        (E0.map fun e₁ => (E0.map fun e₂ => (E0.map fun e₃ => (E0.map fun e₄ =>
          ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₂ aux₃ *
          ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₂ u₁ aux₂ *
          ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₁ u₀ aux₁ *
            geodesicWordMeanFlatProbPred p m (OppCut02 e₄.b e₁.b e₂.b e₃.b)
              (fourEdgeWord hJ e₄.b e₁.b e₂.b e₃.b u₃ u₀ u₁ u₂ aux₄ aux₁ aux₂ aux₃)).sum).sum).sum).sum = 0 := by
    intro u₁ hne
    have hzero : ∀ (b₁ b₂ b₃ b₄ : Bool) aux₁ aux₂ aux₃ aux₄,
        geodesicWordMeanFlatProbPred p m (OppCut02 b₄ b₁ b₂ b₃)
          (fourEdgeWord hJ b₄ b₁ b₂ b₃ u₃ u₀ u₁ u₂ aux₄ aux₁ aux₂ aux₃) = 0 := fun b₁ b₂ b₃ b₄ a₁ a₂ a₃ a₄ => by
      unfold geodesicWordMeanFlatProbPred; refine Finset.sum_eq_zero fun T _ => ?_
      split_ifs with hcut
      · have hc := fourEdgeWord_corners hJ b₄ b₁ b₂ b₃ u₃ u₀ u₁ u₂ a₄ a₁ a₂ a₃
        rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hcut (by rw [hc.1, hc.2.2.1]; exact hne.symm), mul_zero]
      · rfl
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]; simp [E0, symEdges0]
  rw [Finset.sum_eq_single u₃ (fun u₁ _ hne => hne_u1 u₁ hne) (fun h => (h (Finset.mem_univ _)).elim)]
  by_cases hp0 : p u₃ = 0
  · rw [if_pos hp0]
    have hzero : ∀ (b₁ b₂ b₃ b₄ : Bool) aux₁ aux₂ aux₃ aux₄,
        geodesicWordMeanFlatProbPred p m (OppCut02 b₄ b₁ b₂ b₃)
          (fourEdgeWord hJ b₄ b₁ b₂ b₃ u₃ u₀ u₃ u₂ aux₄ aux₁ aux₂ aux₃) = 0 := fun b₁ b₂ b₃ b₄ a₁ a₂ a₃ a₄ => by
      unfold geodesicWordMeanFlatProbPred; refine Finset.sum_eq_zero fun T _ => ?_
      split_ifs
      · have hc := (fourEdgeWord_corners hJ b₄ b₁ b₂ b₃ u₃ u₀ u₃ u₂ a₄ a₁ a₂ a₃).1
        rw [krewerasWeight_prod_eq_zero_of_p_zero p T _ (i := corner0 b₄ b₁ b₂ b₃) (by rw [hc, hp0]), mul_zero]
      · rfl
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]; simp [E0, symEdges0]
  · rw [if_neg hp0]
    have hfac_pt : ∀ (b₁ b₂ b₃ b₄ : Bool) aux₁ aux₂ aux₃ aux₄,
        geodesicWordMeanFlatProbPred p m (OppCut02 b₄ b₁ b₂ b₃)
          (fourEdgeWord hJ b₄ b₁ b₂ b₃ u₃ u₀ u₃ u₂ aux₄ aux₁ aux₂ aux₃) =
        (((p u₃ : ℝ) : ℂ))⁻¹ *
        (let L12 := edgeFactorList b₃ u₃ aux₃ ++ edgeFactorList b₂ u₂ aux₂
         have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases b₃ <;> cases b₂ <;> decide
         geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
           match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
        (let L34 := edgeFactorList b₁ u₃ aux₁ ++ edgeFactorList b₄ u₀ aux₄
         have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases b₁ <;> cases b₄ <;> decide
         geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
           match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
      intro b₁ b₂ b₃ b₄ aux₁ aux₂ aux₃ aux₄
      let k₁ := lenB b₃ + lenB b₂ - 1; let k₂ := lenB b₁ + lenB b₄ - 1
      have hk1 : k₁ + 1 = lenB b₃ + lenB b₂ := by dsimp only [k₁]; cases b₃ <;> cases b₂ <;> rfl
      have hk2 : k₂ + 1 = lenB b₁ + lenB b₄ := by dsimp only [k₂]; cases b₁ <;> cases b₄ <;> rfl
      have htot : (k₁ + 1) + (k₂ + 1) = fourEdgeLen b₄ b₁ b₂ b₃ + 1 := by rw [hk1, hk2, fourEdgeLen_succ]; omega
      let xs : Fin ((k₁ + 1) + (k₂ + 1)) → Fin J₀ × Fin J := fun i =>
        fourEdgeWord hJ b₄ b₁ b₂ b₃ u₃ u₀ u₃ u₂ aux₄ aux₁ aux₂ aux₃ (i.cast htot)
      have hc := fourEdgeWord_corners hJ b₄ b₁ b₂ b₃ u₃ u₀ u₃ u₂ aux₄ aux₁ aux₂ aux₃
      have hxs0 : xs ⟨0, by omega⟩ = u₃ := by
        have : (⟨0, by omega⟩ : Fin ((k₁ + 1) + (k₂ + 1))).cast htot = corner0 b₄ b₁ b₂ b₃ := Fin.ext rfl
        dsimp only [xs]; rw [this, hc.1]
      have hxs1 : xs ⟨k₁ + 1, by omega⟩ = u₃ := by
        have : (⟨k₁ + 1, by omega⟩ : Fin ((k₁ + 1) + (k₂ + 1))).cast htot = corner2 b₄ b₁ b₂ b₃ := Fin.ext hk1
        dsimp only [xs]; rw [this, hc.2.2.1]
      have hcf := geodesicWordMeanFlatProbPred_cutZero_factor (k₁ := k₁) (k₂ := k₂) p m xs (hxs1.trans hxs0.symm) (by rwa [hxs0])
      rw [hxs0] at hcf
      have hcast_pred : geodesicWordMeanFlatProbPred p m (OppCut02 b₄ b₁ b₂ b₃)
          (fourEdgeWord hJ b₄ b₁ b₂ b₃ u₃ u₀ u₃ u₂ aux₄ aux₁ aux₂ aux₃) =
          geodesicWordMeanFlatProbPred p m (fun T : RootedCactus ((k₁ + 1 + k₂) + 1) => SameKreweras T ⟨0, by omega⟩ ⟨k₁ + 1, by omega⟩) xs := by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> rfl
      rw [hcast_pred, hcf]
      have hL1 : geodesicWordMeanFlatProb p m (fun i : Fin (k₁ + 1) => xs (Fin.castAdd (k₂ + 1) i)) =
          (let L12 := edgeFactorList b₃ u₃ aux₃ ++ edgeFactorList b₂ u₂ aux₂
           have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases b₃ <;> cases b₂ <;> decide
           geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
             match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> (congr 1; funext i; fin_cases i <;> rfl)
      have hL2 : geodesicWordMeanFlatProb p m (fun i : Fin (k₂ + 1) => xs (Fin.natAdd (k₁ + 1) i)) =
          (let L34 := edgeFactorList b₁ u₃ aux₁ ++ edgeFactorList b₄ u₀ aux₄
           have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases b₁ <;> cases b₄ <;> decide
           geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
             match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) := by
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> (congr 1; funext i; fin_cases i <;> rfl)
      rw [hL1, hL2]
    simp_rw [hfac_pt]
    have hfactor4 : (E0.map fun e₁ => (E0.map fun e₂ => (E0.map fun e₃ => (E0.map fun e₄ =>
          ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₂ aux₃ *
          ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₂ u₃ aux₂ *
          ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₃ u₀ aux₁ *
            ((((p u₃ : ℝ) : ℂ))⁻¹ *
              (let L12 := edgeFactorList e₃.b u₃ aux₃ ++ edgeFactorList e₂.b u₂ aux₂
               have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases e₃.b <;> cases e₂.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
                 match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
              (let L34 := edgeFactorList e₁.b u₃ aux₁ ++ edgeFactorList e₄.b u₀ aux₄
               have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases e₁.b <;> cases e₄.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
                 match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))))).sum).sum).sum).sum =
        (((p u₃ : ℝ) : ℂ))⁻¹ * twoEdgeFlatSum hl hJ p m E0 E0 u₃ u₂ * twoEdgeFlatSum hl hJ p m E0 E0 u₃ u₀ := by
      unfold twoEdgeFlatSum
      have hterm : ∀ (e₁ e₂ e₃ e₄ : FlatEdgeSpec J₀ J h),
          (∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
           ∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₂ aux₃ *
           ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₂ u₃ aux₂ *
           ∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₃ u₀ aux₁ *
            ((((p u₃ : ℝ) : ℂ))⁻¹ *
              (let L12 := edgeFactorList e₃.b u₃ aux₃ ++ edgeFactorList e₂.b u₂ aux₂
               have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases e₃.b <;> cases e₂.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
                 match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
              (let L34 := edgeFactorList e₁.b u₃ aux₁ ++ edgeFactorList e₄.b u₀ aux₄
               have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases e₁.b <;> cases e₄.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
                 match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))))) =
          (((p u₃ : ℝ) : ℂ))⁻¹ *
            (∑ aux₃ : EdgeAux e₃.b J₀ J, edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₂ aux₃ *
             ∑ aux₂ : EdgeAux e₂.b J₀ J, edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₂ u₃ aux₂ *
              (let L12 := edgeFactorList e₃.b u₃ aux₃ ++ edgeFactorList e₂.b u₂ aux₂
               have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases e₃.b <;> cases e₂.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
                 match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))) *
            (∑ aux₁ : EdgeAux e₁.b J₀ J, edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₃ u₀ aux₁ *
             ∑ aux₄ : EdgeAux e₄.b J₀ J, edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ aux₄ *
              (let L34 := edgeFactorList e₁.b u₃ aux₁ ++ edgeFactorList e₄.b u₀ aux₄
               have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases e₁.b <;> cases e₄.b <;> decide
               geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
                 match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))) := by
        intro e₁ e₂ e₃ e₄
        let e : EdgeAux e₄.b J₀ J × EdgeAux e₃.b J₀ J × EdgeAux e₂.b J₀ J × EdgeAux e₁.b J₀ J ≃
            EdgeAux e₃.b J₀ J × EdgeAux e₂.b J₀ J × EdgeAux e₁.b J₀ J × EdgeAux e₄.b J₀ J :=
          { toFun := fun ⟨a₄, a₃, a₂, a₁⟩ => ⟨a₃, a₂, a₁, a₄⟩
            invFun := fun ⟨a₃, a₂, a₁, a₄⟩ => ⟨a₄, a₃, a₂, a₁⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        trans ∑ q : EdgeAux e₄.b J₀ J × EdgeAux e₃.b J₀ J × EdgeAux e₂.b J₀ J × EdgeAux e₁.b J₀ J,
            edgeFactorWeight hl hJ e₄.b e₄.c e₄.ζ u₀ u₃ q.1 *
            (edgeFactorWeight hl hJ e₃.b e₃.c e₃.ζ u₃ u₂ q.2.1 *
            (edgeFactorWeight hl hJ e₂.b e₂.c e₂.ζ u₂ u₃ q.2.2.1 *
            (edgeFactorWeight hl hJ e₁.b e₁.c e₁.ζ u₃ u₀ q.2.2.2 *
              ((((p u₃ : ℝ) : ℂ))⁻¹ *
                (let L12 := edgeFactorList e₃.b u₃ q.2.1 ++ edgeFactorList e₂.b u₂ q.2.2.1
                 have hpos12 : 0 < L12.length := by simp only [L12, List.length_append, edgeFactorList_length]; cases e₃.b <;> cases e₂.b <;> decide
                 geodesicWordMeanFlatProb p m (fun i : Fin (L12.length - 1 + 1) =>
                   match L12.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩))) *
                (let L34 := edgeFactorList e₁.b u₃ q.2.2.2 ++ edgeFactorList e₄.b u₀ q.1
                 have hpos34 : 0 < L34.length := by simp only [L34, List.length_append, edgeFactorList_length]; cases e₁.b <;> cases e₄.b <;> decide
                 geodesicWordMeanFlatProb p m (fun i : Fin (L34.length - 1 + 1) =>
                   match L34.get (i.cast (by omega)) with | .joint z => z | .old α => (α, ⟨0, hJ⟩)))))))
        · simp only [Fintype.sum_prod_type, Finset.mul_sum]
        · rw [← e.symm.sum_comp]; dsimp only [e, Equiv.coe_fn_symm_mk]
          symm
          simp only [Fintype.sum_prod_type]
          have hfac4 : ∀ (c : ℂ) {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
              (f₁ : α → ℂ) (f₂ : α → β → ℂ) (f₃ : γ → ℂ) (f₄ : γ → δ → ℂ),
              c * (∑ a : α, f₁ a * ∑ b : β, f₂ a b) * (∑ g : γ, f₃ g * ∑ d : δ, f₄ g d) =
              ∑ a : α, ∑ b : β, ∑ g : γ, ∑ d : δ, f₁ a * (f₂ a b * (f₃ g * (f₄ g d * c))) := by
            intro c α β γ δ _ _ _ _ f₁ f₂ f₃ f₄
            have h1 : ∀ a : α, f₁ a * ∑ b : β, f₂ a b = ∑ b : β, f₁ a * f₂ a b := fun a => Finset.mul_sum _ _ _
            have h2 : ∀ g : γ, f₃ g * ∑ d : δ, f₄ g d = ∑ d : δ, f₃ g * f₄ g d := fun g => Finset.mul_sum _ _ _
            simp_rw [h1, h2]
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          refine (hfac4 _ _ _ _ _).trans ?_
          refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun a₂ _ =>
            Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₄ _ => by ring
      simp_rw [hterm]
      simp only [E0, symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
    rw [hfactor4, twoEdgeFlatSum_eq_const hl hJ₀ hJ p m hm_cyc hm_rev hm1 u₃ u₂ ξ (hpos u₃ u₂),
      twoEdgeFlatSum_eq_const hl hJ₀ hJ p m hm_cyc hm_rev hm1 u₃ u₀ ξ (hpos u₃ u₀)]; ring

theorem evalFlatCoord4Pred_oppBoth_eq_const {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ}
    (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (ξ : HsHead s h) (idx : HeadIdx4 h) :
    let sd := flatSymData hl (s := s) (h := h) hJ p m
    let E0 := symEdges0 sd ξ
    evalFlatCoord4Pred hl hJ p m (fun b₁ b₂ b₃ b₄ T => OppCut02 b₁ b₂ b₃ b₄ T ∧ OppCut13 b₁ b₂ b₃ b₄ T)
        E0 E0 E0 E0 idx =
      ∑ u₀ : Fin J₀ × Fin J,
        cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₀ u₀ u₀ *
        geodesicWordMeanFlatProbPred p m
          (fun T => OppCut02 false false false false T ∧ OppCut13 false false false false T)
          (fourEdgeWord hJ false false false false u₀ u₀ u₀ u₀ PUnit.unit PUnit.unit PUnit.unit PUnit.unit) := by
  intro sd E0
  have hall_eq : ∀ (b₁ b₂ b₃ b₄ : Bool) (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J) aux₁ aux₂ aux₃ aux₄,
      ¬ (u₁ = u₀ ∧ u₂ = u₀ ∧ u₃ = u₀) →
      geodesicWordMeanFlatProbPred p m (fun T => OppCut02 b₁ b₂ b₃ b₄ T ∧ OppCut13 b₁ b₂ b₃ b₄ T)
        (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) = 0 := by
    intro b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄ hnot
    unfold geodesicWordMeanFlatProbPred; refine Finset.sum_eq_zero fun T _ => ?_
    split_ifs with hboth
    · have h01 : corner0 b₁ b₂ b₃ b₄ < corner1 b₁ b₂ b₃ b₄ := by change 0 < lenB b₄; cases b₄ <;> decide
      have h12 : corner1 b₁ b₂ b₃ b₄ < corner2 b₁ b₂ b₃ b₄ := by change lenB b₄ < lenB b₄ + lenB b₃; cases b₃ <;> cases b₄ <;> decide
      have h23 : corner2 b₁ b₂ b₃ b₄ < corner3 b₁ b₂ b₃ b₄ := by change lenB b₄ + lenB b₃ < lenB b₄ + lenB b₃ + lenB b₂; cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
      have hs01 : SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner1 b₁ b₂ b₃ b₄) :=
        kreweras_opp_both_implies_adj T _ _ _ _ h01 h12 h23 hboth.1 hboth.2
      have hs02 : SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner2 b₁ b₂ b₃ b₄) := hboth.1
      have hs03 : SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner3 b₁ b₂ b₃ b₄) := hs01.trans hboth.2
      have hc := fourEdgeWord_corners hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄
      by_cases h1 : u₁ = u₀
      · by_cases h2 : u₂ = u₀
        · have h3 : u₃ ≠ u₀ := fun h3 => hnot ⟨h1, h2, h3⟩
          rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hs01 (by rw [hc.1, hc.2.1]; exact h3.symm), mul_zero]
        · rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hs02 (by rw [hc.1, hc.2.2.1]; exact Ne.symm h2), mul_zero]
      · rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hs03 (by rw [hc.1, hc.2.2.2]; exact Ne.symm h1), mul_zero]
    · rfl
  have hα_diag : ∀ u : Fin J₀ × Fin J, symAlpha sd ξ u u = 1 := fun u => by
    unfold symAlpha; rw [if_neg (by dsimp only [sd, flatSymData]; tauto)]
  have hβ_diag : ∀ u : Fin J₀ × Fin J, symBeta sd ξ u u = 0 := fun u => by
    unfold symBeta; rw [if_neg (by dsimp only [sd, flatSymData]; tauto)]
  have helem_diag : ∀ (b₁ b₂ b₃ b₄ : Bool) (c₁ c₂ c₃ c₄ : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) ζ₁ ζ₂ ζ₃ ζ₄,
      elemFlatFourCycleCoordPred hl hJ p m (fun b₁ b₂ b₃ b₄ T => OppCut02 b₁ b₂ b₃ b₄ T ∧ OppCut13 b₁ b₂ b₃ b₄ T)
        b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ idx =
      ∑ u₀, cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₀ u₀ u₀ *
        ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₀ aux₄ *
        ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₀ u₀ aux₃ *
        ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₀ u₀ aux₂ *
        ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₀ u₀ aux₁ *
          geodesicWordMeanFlatProbPred p m (fun T => OppCut02 b₁ b₂ b₃ b₄ T ∧ OppCut13 b₁ b₂ b₃ b₄ T)
            (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₀ u₀ u₀ aux₁ aux₂ aux₃ aux₄) := by
    intro b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄
    unfold elemFlatFourCycleCoordPred; refine Finset.sum_congr rfl fun u₀ _ => ?_
    rw [Finset.sum_eq_single u₀ (fun u₁ _ h1 => Finset.sum_eq_zero fun u₂ _ => Finset.sum_eq_zero fun u₃ _ => by
      simp [hall_eq b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ _ _ _ _ (fun h => h1 h.1)])
      (fun h => (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single u₀ (fun u₂ _ h2 => Finset.sum_eq_zero fun u₃ _ => by
      simp [hall_eq b₁ b₂ b₃ b₄ u₀ u₀ u₂ u₃ _ _ _ _ (fun h => h2 h.2.1)])
      (fun h => (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single u₀ (fun u₃ _ h3 => by
      simp [hall_eq b₁ b₂ b₃ b₄ u₀ u₀ u₀ u₃ _ _ _ _ (fun h => h3 h.2.2)])
      (fun h => (h (Finset.mem_univ _)).elim)]
  unfold evalFlatCoord4Pred
  simp only [E0, symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp_rw [helem_diag]
  have hwt_t : ∀ u aux, edgeFactorWeight hl hJ true (symBeta sd ξ) ξ.toSub.val u u aux = 0 := fun u aux => by
    simp [edgeFactorWeight, hβ_diag u]
  have hwt_f : ∀ u aux, edgeFactorWeight hl (h := h) hJ false (symAlpha sd ξ) 0 u u aux = 1 := fun u aux => by
    simp [edgeFactorWeight, hα_diag u]
  simp only [hwt_t, hwt_f, zero_mul, one_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
  refine Finset.sum_congr rfl fun u₀ _ => by
    simp [EdgeAux]

/-- Exact `ξ`-independent opposite-cut constant. -/
def oppCutConst {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (idx : HeadIdx4 h) : ℂ :=
  (∑ u₀, ∑ u₁, ∑ u₃, if p u₀ = 0 then 0 else
      cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₀ u₃ * (((p u₀ : ℝ) : ℂ))⁻¹ *
      geodesicWordMeanFlatProb p m ![u₀, u₃] * geodesicWordMeanFlatProb p m ![u₀, u₁]) +
  (∑ u₀, ∑ u₂, ∑ u₃, if p u₃ = 0 then 0 else
      cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₃ u₂ u₃ * (((p u₃ : ℝ) : ℂ))⁻¹ *
      geodesicWordMeanFlatProb p m ![u₃, u₂] * geodesicWordMeanFlatProb p m ![u₃, u₀]) -
  (∑ u₀, cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₀ u₀ u₀ *
    geodesicWordMeanFlatProbPred p m (fun T => OppCut02 false false false false T ∧ OppCut13 false false false false T)
      (fourEdgeWord hJ false false false false u₀ u₀ u₀ u₀ PUnit.unit PUnit.unit PUnit.unit PUnit.unit))

/-- Adjacent positions in the same Kreweras block force a singleton block in `cactusBlockSet T`. -/
theorem sameKreweras_adj_singleton {k : ℕ} (T : RootedCactus (k + 1)) {i j : Fin (k + 1)}
    (hadj : i.val + 1 = j.val) (hsame : SameKreweras T i j) :
    {i} ∈ cactusBlockSet T := by
  have hlt : i < j := by change i.val < j.val; omega
  have hns := (kreweras_same_iff_no_straddle T i j hlt).mp hsame
  obtain ⟨A, hA, hiA⟩ := (cactusToNCPFun T).cover i
  rcases hns A hA with h1 | h2
  · have hEq : A = {i} := by
      ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy => Fin.ext (by have := h1 y hy; have h1v : i.val ≤ y.val := this.1; have h2v : y.val < j.val := this.2; omega),
        fun hy => hy ▸ hiA⟩
    exact hEq ▸ hA
  · exfalso; rcases h2 i hiA with hlt' | hge'
    · exact lt_irrefl i hlt'
    · exact not_lt_of_ge hge' hlt

theorem sameKreweras_zero_last_singleton {k : ℕ} (hk : 0 < k) (T : RootedCactus (k + 1))
    (hsame : SameKreweras T 0 ⟨k, Nat.lt_succ_self k⟩) :
    {⟨k, Nat.lt_succ_self k⟩} ∈ cactusBlockSet T := by
  have hlt : (0 : Fin (k + 1)) < ⟨k, Nat.lt_succ_self k⟩ := by change 0 < k; exact hk
  have hns := (kreweras_same_iff_no_straddle T 0 ⟨k, Nat.lt_succ_self k⟩ hlt).mp hsame
  obtain ⟨A, hA, hkA⟩ := (cactusToNCPFun T).cover ⟨k, Nat.lt_succ_self k⟩
  rcases hns A hA with h1 | h2
  · exfalso; exact lt_irrefl _ (h1 _ hkA).2
  · have hEq : A = {⟨k, Nat.lt_succ_self k⟩} := by
      ext y; simp only [Finset.mem_singleton]
      constructor
      · intro hy; rcases h2 y hy with hlt0 | hgek
        · exact (Nat.not_lt_zero y.val hlt0).elim
        · exact Fin.ext (le_antisymm (Nat.le_of_lt_succ y.isLt) hgek)
      · rintro rfl; exact hkA
    exact hEq ▸ hA

private theorem cumulantProdFlat_eq_zero_of_singleton {k J₀ : ℕ} (m : List (Fin J₀) → ℂ)
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (T : RootedCactus (k + 1)) (αs : Fin (k + 1) → Fin J₀)
    {x : Fin (k + 1)} (hmem : {x} ∈ cactusBlockSet T) :
    cumulantProdFlat J₀ m T αs = 0 := by
  rw [cumulantProdFlat_eq_prod_blockSet]
  refine Finset.prod_eq_zero hmem ?_
  unfold blockCumulantFlat; simp only [Finset.card_singleton, OfNat.one_ne_ofNat, ↓reduceIte]; exact hm1 _

/-- On any edge tuple where every `b = true` symbol vanishes on the diagonal (`u = v`) and `κ₁ = 0`,
`NoOppCut` and `DistinctCorners` coincide identically at the value level. -/
theorem elemFlatFourCycleCoordPred_noCut_eq_distinct {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (b₁ b₂ b₃ b₄ : Bool)
    (c₁ c₂ c₃ c₄ : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
    (hc₁ : b₁ = true → ∀ u, c₁ u u = 0) (hc₂ : b₂ = true → ∀ u, c₂ u u = 0)
    (hc₃ : b₃ = true → ∀ u, c₃ u u = 0) (hc₄ : b₄ = true → ∀ u, c₄ u u = 0)
    (ζ₁ ζ₂ ζ₃ ζ₄ : HeadIdx4 h → ℂ) (idx : HeadIdx4 h) :
    elemFlatFourCycleCoordPred hl hJ p m NoOppCut b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ idx =
      elemFlatFourCycleCoordPred hl hJ p m DistinctCorners b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ idx := by
  unfold elemFlatFourCycleCoordPred
  refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ => ?_; congr 1
  refine Finset.sum_congr rfl fun a₄ _ => ?_
  by_cases h4 : edgeFactorWeight hl hJ b₄ c₄ ζ₄ u₀ u₃ a₄ = 0
  · simp [h4]
  congr 1; refine Finset.sum_congr rfl fun a₃ _ => ?_
  by_cases h3 : edgeFactorWeight hl hJ b₃ c₃ ζ₃ u₃ u₂ a₃ = 0
  · simp [h3]
  congr 1; refine Finset.sum_congr rfl fun a₂ _ => ?_
  by_cases h2 : edgeFactorWeight hl hJ b₂ c₂ ζ₂ u₂ u₁ a₂ = 0
  · simp [h2]
  congr 1; refine Finset.sum_congr rfl fun a₁ _ => ?_
  by_cases h1 : edgeFactorWeight hl hJ b₁ c₁ ζ₁ u₁ u₀ a₁ = 0
  · simp [h1]
  congr 1; unfold geodesicWordMeanFlatProbPred
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hd : DistinctCorners b₁ b₂ b₃ b₄ T
  · rw [if_pos ⟨hd.2.1, hd.2.2.2.2.1⟩, if_pos hd]
  · rw [if_neg hd]
    split_ifs with hn
    · have hc := fourEdgeWord_corners hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄
      have hcases : SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner1 b₁ b₂ b₃ b₄) ∨
          SameKreweras T (corner1 b₁ b₂ b₃ b₄) (corner2 b₁ b₂ b₃ b₄) ∨
          SameKreweras T (corner2 b₁ b₂ b₃ b₄) (corner3 b₁ b₂ b₃ b₄) ∨
          SameKreweras T (corner0 b₁ b₂ b₃ b₄) (corner3 b₁ b₂ b₃ b₄) := by
        unfold DistinctCorners at hd; unfold NoOppCut OppCut02 OppCut13 at hn; tauto
      rcases hcases with hs01 | hs12 | hs23 | hs03
      · cases b₄
        · rw [cumulantProdFlat_eq_zero_of_singleton m hm1 T _ (sameKreweras_adj_singleton T (by change 0 + 1 = lenB false; rfl) hs01), zero_mul]
        · by_cases hu : u₀ = u₃
          · exfalso; apply h4; subst hu; simp [edgeFactorWeight, hc₄ rfl]
          · rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hs01 (by rw [hc.1, hc.2.1]; exact hu), mul_zero]
      · cases b₃
        · rw [cumulantProdFlat_eq_zero_of_singleton m hm1 T _ (sameKreweras_adj_singleton T (by change lenB b₄ + 1 = lenB b₄ + lenB false; rfl) hs12), zero_mul]
        · by_cases hu : u₃ = u₂
          · exfalso; apply h3; subst hu; simp [edgeFactorWeight, hc₃ rfl]
          · rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hs12 (by rw [hc.2.1, hc.2.2.1]; exact hu), mul_zero]
      · cases b₂
        · rw [cumulantProdFlat_eq_zero_of_singleton m hm1 T _ (sameKreweras_adj_singleton T (by change lenB b₄ + lenB b₃ + 1 = lenB b₄ + lenB b₃ + lenB false; rfl) hs23), zero_mul]
        · by_cases hu : u₂ = u₁
          · exfalso; apply h2; subst hu; simp [edgeFactorWeight, hc₂ rfl]
          · rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hs23 (by rw [hc.2.2.1, hc.2.2.2]; exact hu), mul_zero]
      · cases b₁
        · have hk_pos : 0 < fourEdgeLen false b₂ b₃ b₄ := by
            have := fourEdgeLen_succ false b₂ b₃ b₄; cases b₂ <;> cases b₃ <;> cases b₄ <;> simp [lenB] at this <;> omega
          have hlast : corner3 false b₂ b₃ b₄ = ⟨fourEdgeLen false b₂ b₃ b₄, Nat.lt_succ_self _⟩ := by
            apply Fin.ext; change lenB b₄ + lenB b₃ + lenB b₂ = fourEdgeLen false b₂ b₃ b₄
            have := fourEdgeLen_succ false b₂ b₃ b₄; cases b₂ <;> cases b₃ <;> cases b₄ <;> simp [lenB] at this ⊢ <;> omega
          have h0eq : corner0 false b₂ b₃ b₄ = 0 := Fin.ext rfl
          rw [cumulantProdFlat_eq_zero_of_singleton m hm1 T _ (sameKreweras_zero_last_singleton hk_pos T (by rw [← h0eq, ← hlast]; exact hs03)), zero_mul]
        · by_cases hu : u₁ = u₀
          · exfalso; apply h1; subst hu; simp [edgeFactorWeight, hc₁ rfl]
          · rw [krewerasWeight_prod_eq_zero_of_same_ne p T _ hs03 (by rw [hc.1, hc.2.2.2]; exact Ne.symm hu), mul_zero]
    · rfl

/-- **Master Undifferentiated Opposite-Cut Cancellation:** for every `ξ` with `∀ u v, 0 < 1 + symC sd u v ξ ξ`,
`modelFourCycleFlat ξ - modelFourCycleFlatDistinct ξ` equals a `ξ`-independent constant! -/
theorem modelFourCycleFlat_sub_distinct_const {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (ξ : HsHead s h)
    (hpos : ∀ u v, 0 < 1 + symC (flatSymData hl (s := s) (h := h) hJ p m) u v ξ ξ) :
    modelFourCycleFlat hl (s := s) (h := h) hJ p m ξ -
      modelFourCycleFlatDistinct hl (s := s) (h := h) hJ p m ξ =
    (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h (oppCutConst hl hJ p m), hermCyclicProj_mem h _⟩ := by
  let sd := flatSymData hl (s := s) (h := h) hJ p m
  let E0 := symEdges0 sd ξ
  have hcoord : ∀ idx : HeadIdx4 h,
      evalFlatCoord4Pred hl hJ p m (fun _ _ _ _ _ => True) E0 E0 E0 E0 idx -
        evalFlatCoord4Pred hl hJ p m DistinctCorners E0 E0 E0 E0 idx =
      oppCutConst hl hJ p m idx := fun idx => by
    have hE0_diag : ∀ e ∈ E0, e.b = true → ∀ u, e.c u u = 0 := by
      intro e he hb u; simp only [E0, symEdges0, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact absurd hb Bool.false_ne_true
      · dsimp only; unfold symBeta; dsimp only [sd, flatSymData]; rw [if_neg (by tauto)]
    have hno_dist : evalFlatCoord4Pred hl hJ p m NoOppCut E0 E0 E0 E0 idx =
        evalFlatCoord4Pred hl hJ p m DistinctCorners E0 E0 E0 E0 idx := by
      have hterm : ∀ e₁ ∈ E0, ∀ e₂ ∈ E0, ∀ e₃ ∈ E0, ∀ e₄ ∈ E0,
          elemFlatFourCycleCoordPred hl hJ p m NoOppCut e₁.b e₂.b e₃.b e₄.b e₁.c e₂.c e₃.c e₄.c e₁.ζ e₂.ζ e₃.ζ e₄.ζ idx =
          elemFlatFourCycleCoordPred hl hJ p m DistinctCorners e₁.b e₂.b e₃.b e₄.b e₁.c e₂.c e₃.c e₄.c e₁.ζ e₂.ζ e₃.ζ e₄.ζ idx :=
        fun e₁ he₁ e₂ he₂ e₃ he₃ e₄ he₄ =>
          elemFlatFourCycleCoordPred_noCut_eq_distinct hl hJ p m hm1 e₁.b e₂.b e₃.b e₄.b e₁.c e₂.c e₃.c e₄.c
            (hE0_diag e₁ he₁) (hE0_diag e₂ he₂) (hE0_diag e₃ he₃) (hE0_diag e₄ he₄) e₁.ζ e₂.ζ e₃.ζ e₄.ζ idx
      have hmap : ∀ (L : List (FlatEdgeSpec J₀ J h)) (f g : FlatEdgeSpec J₀ J h → ℂ),
          (∀ e ∈ L, f e = g e) → (L.map f).sum = (L.map g).sum := fun L f g h =>
        congrArg List.sum (List.map_congr_left h)
      unfold evalFlatCoord4Pred
      exact hmap E0 _ _ fun e₁ he₁ => hmap E0 _ _ fun e₂ he₂ => hmap E0 _ _ fun e₃ he₃ =>
        hmap E0 _ _ fun e₄ he₄ => hterm e₁ he₁ e₂ he₂ e₃ he₃ e₄ he₄
    rw [← hno_dist]
    have hie_geo : ∀ (b₁ b₂ b₃ b₄ : Bool) xs,
        geodesicWordMeanFlatProbPred p m (fun _ => True) xs =
          geodesicWordMeanFlatProbPred p m (NoOppCut b₁ b₂ b₃ b₄) xs +
          geodesicWordMeanFlatProbPred p m (OppCut02 b₁ b₂ b₃ b₄) xs +
          geodesicWordMeanFlatProbPred p m (OppCut13 b₁ b₂ b₃ b₄) xs -
          geodesicWordMeanFlatProbPred p m (fun T => OppCut02 b₁ b₂ b₃ b₄ T ∧ OppCut13 b₁ b₂ b₃ b₄ T) xs := by
      intro b₁ b₂ b₃ b₄ xs; unfold geodesicWordMeanFlatProbPred
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => by
        by_cases h1 : OppCut02 b₁ b₂ b₃ b₄ T <;> by_cases h2 : OppCut13 b₁ b₂ b₃ b₄ T <;> simp [NoOppCut, h1, h2]
    have hie_elem : ∀ (b₁ b₂ b₃ b₄ : Bool) (c₁ c₂ c₃ c₄ : Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
        (ζ₁ ζ₂ ζ₃ ζ₄ : HeadIdx4 h → ℂ),
        elemFlatFourCycleCoordPred hl hJ p m (fun _ _ _ _ _ => True) b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ idx =
        elemFlatFourCycleCoordPred hl hJ p m NoOppCut b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ idx +
        elemFlatFourCycleCoordPred hl hJ p m OppCut02 b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ idx +
        elemFlatFourCycleCoordPred hl hJ p m OppCut13 b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ idx -
        elemFlatFourCycleCoordPred hl hJ p m (fun b₁ b₂ b₃ b₄ T => OppCut02 b₁ b₂ b₃ b₄ T ∧ OppCut13 b₁ b₂ b₃ b₄ T)
          b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ idx := fun b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ ζ₁ ζ₂ ζ₃ ζ₄ => by
      unfold elemFlatFourCycleCoordPred
      simp only [hie_geo, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hie_eval : evalFlatCoord4Pred hl hJ p m (fun _ _ _ _ _ => True) E0 E0 E0 E0 idx -
          evalFlatCoord4Pred hl hJ p m NoOppCut E0 E0 E0 E0 idx =
        evalFlatCoord4Pred hl hJ p m OppCut02 E0 E0 E0 E0 idx +
          evalFlatCoord4Pred hl hJ p m OppCut13 E0 E0 E0 E0 idx -
          evalFlatCoord4Pred hl hJ p m (fun b₁ b₂ b₃ b₄ T => OppCut02 b₁ b₂ b₃ b₄ T ∧ OppCut13 b₁ b₂ b₃ b₄ T)
            E0 E0 E0 E0 idx := by
      unfold evalFlatCoord4Pred
      simp only [E0, symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp_rw [hie_elem]; ring
    rw [hie_eval, evalFlatCoord4Pred_oppCut02_eq_const hl hJ₀ hJ p m hm_cyc hm_rev hm1 ξ hpos idx,
      evalFlatCoord4Pred_oppCut13_eq_const hl hJ₀ hJ p m hm_cyc hm_rev hm1 ξ hpos idx,
      evalFlatCoord4Pred_oppBoth_eq_const hl hJ p m ξ idx]; rfl
  apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; funext idx
  change (hermCyclicProj h (evalFlatCoord4Pred hl hJ p m (fun _ _ _ _ _ => True) E0 E0 E0 E0) -
      hermCyclicProj h (evalFlatCoord4Pred hl hJ p m DistinctCorners E0 E0 E0 E0)) idx =
    hermCyclicProj h (oppCutConst hl hJ p m) idx
  rw [← map_sub]
  exact congrFun (congrArg (hermCyclicProj h) (funext hcoord)) idx

/-- `modelFourCycleFlat` is `C²` (`ContDiffAt ℝ 2`) at every `ξ` where `∀ u v, 0 < 1 + symC sd u v ξ ξ`. -/
theorem contDiffAt_two_modelFourCycleFlat {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ : 0 < J)
    (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (ξ : HsHead s h)
    (hpos : ∀ u v, 0 < 1 + symC (flatSymData hl (s := s) (h := h) hJ p m) u v ξ ξ) :
    ContDiffAt ℝ 2 (modelFourCycleFlat hl (s := s) (h := h) hJ p m) ξ := by
  let sd := flatSymData hl (s := s) (h := h) hJ p m
  have hinv_cd : ∀ u v, ContDiffAt ℝ 2 (fun x : HsHead s h => ((symInvSqrt sd u v x : ℝ) : ℂ)) ξ := fun u v => by
    let B : HsHead s h →L[ℝ] HsHead s h →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a => LinearMap.toContinuousLinearMap (symC sd u v a)
          map_add' := fun a b => by ext c; simp [map_add]
          map_smul' := fun r a => by ext c; simp [map_smul] }
    have hB_cd : ContDiffAt ℝ 2 (fun x : HsHead s h => 1 + symC sd u v x x) ξ :=
      contDiffAt_const.add (B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)).contDiffAt
    have hsq_cd : ContDiffAt ℝ 2 (fun x : HsHead s h => Real.sqrt (1 + symC sd u v x x)) ξ :=
      (Real.contDiffAt_sqrt (by linarith [hpos u v])).comp ξ hB_cd
    have hinv_r : ContDiffAt ℝ 2 (fun x : HsHead s h => symInvSqrt sd u v x) ξ :=
      hsq_cd.inv (Real.sqrt_pos.mpr (hpos u v)).ne'
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hinv_r
  have hA_cd : ∀ u v, ContDiffAt ℝ 2 (fun x : HsHead s h => sd.A u v x) ξ := fun u v =>
    (LinearMap.toContinuousLinearMap (sd.A u v)).contDiff.contDiffAt
  have hα_cd : ∀ u v, ContDiffAt ℝ 2 (fun x : HsHead s h => symAlpha sd x u v) ξ := fun u v => by
    unfold symAlpha; split_ifs
    · exact (hinv_cd u v).mul (contDiffAt_const.sub (hA_cd u v))
    · exact contDiffAt_const
  have hβ_cd : ∀ u v, ContDiffAt ℝ 2 (fun x : HsHead s h => symBeta sd x u v) ξ := fun u v => by
    unfold symBeta; split_ifs
    · exact hinv_cd u v
    · exact contDiffAt_const
  have hT_cd : ∀ (u w t v : Fin J₀ × Fin J),
      ContDiffAt ℝ 2 (fun x : HsHead s h => cellDressedTensor hl hJ x.toSub.val u w t v) ξ :=
    fun u w t v =>
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun x : HsHead s h => cellDressedTensor hl hJ x.toSub.val u w t v
           map_add' := fun a b => by rw [HsHead.add_toSub, Submodule.coe_add, cellDressedTensor_add]
           map_smul' := fun r a => by rw [HsHead.smul_toSub, Submodule.coe_smul, cellDressedTensor_smul_real]; simp [Complex.real_smul] } :
           HsHead s h →ₗ[ℝ] ℂ)).contDiff.contDiffAt
  have hwt_cd : ∀ (b : Bool) u v (aux : EdgeAux b J₀ J),
      ContDiffAt ℝ 2 (fun x : HsHead s h =>
        edgeFactorWeight hl hJ b (if b then symBeta sd x else symAlpha sd x)
          (if b then x.toSub.val else 0) u v aux) ξ := fun b u v aux => by
    cases b with
    | false => simpa [edgeFactorWeight] using hα_cd u v
    | true => simpa [edgeFactorWeight] using ((contDiffAt_const.mul (hβ_cd u v)).mul (hT_cd u aux.1 aux.2 v))
  have hcoord_cd : ∀ idx : HeadIdx4 h,
      ContDiffAt ℝ 2 (fun x : HsHead s h =>
        evalFlatCoord4Pred hl hJ p m (fun _ _ _ _ _ => True)
          (symEdges0 sd x) (symEdges0 sd x) (symEdges0 sd x) (symEdges0 sd x) idx) ξ := fun idx => by
    have heq : (fun x : HsHead s h =>
          evalFlatCoord4Pred hl hJ p m (fun _ _ _ _ _ => True)
            (symEdges0 sd x) (symEdges0 sd x) (symEdges0 sd x) (symEdges0 sd x) idx) =
        fun x : HsHead s h =>
          ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
            elemFlatFourCycleCoordPred hl hJ p m (fun _ _ _ _ _ => True) b₁ b₂ b₃ b₄
              (if b₁ then symBeta sd x else symAlpha sd x)
              (if b₂ then symBeta sd x else symAlpha sd x)
              (if b₃ then symBeta sd x else symAlpha sd x)
              (if b₄ then symBeta sd x else symAlpha sd x)
              (if b₁ then x.toSub.val else 0) (if b₂ then x.toSub.val else 0)
              (if b₃ then x.toSub.val else 0) (if b₄ then x.toSub.val else 0) idx := by
      funext x; unfold evalFlatCoord4Pred
      simp only [symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
    rw [heq]
    refine ContDiffAt.sum fun b₁ _ => ContDiffAt.sum fun b₂ _ => ContDiffAt.sum fun b₃ _ => ContDiffAt.sum fun b₄ _ => ?_
    unfold elemFlatFourCycleCoordPred
    refine ContDiffAt.sum fun u₀ _ => ContDiffAt.sum fun u₁ _ => ContDiffAt.sum fun u₂ _ => ContDiffAt.sum fun u₃ _ =>
      contDiffAt_const.mul (ContDiffAt.sum fun a₄ _ =>
        (hwt_cd b₄ u₀ u₃ a₄).mul (ContDiffAt.sum fun a₃ _ =>
          (hwt_cd b₃ u₃ u₂ a₃).mul (ContDiffAt.sum fun a₂ _ =>
            (hwt_cd b₂ u₂ u₁ a₂).mul (ContDiffAt.sum fun a₁ _ =>
              (hwt_cd b₁ u₁ u₀ a₁).mul contDiffAt_const))))
  let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h f, hermCyclicProj_mem h f⟩
        map_add' := fun f g => by apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; simp [map_add]
        map_smul' := fun r f => by apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; simp [map_smul] }
  exact projCLM.contDiff.contDiffAt.comp ξ (contDiffAt_pi.mpr fun idx => hcoord_cd idx)

/-- **Jet-Return Bridge for Opposite-Cut Cancellation:** along any line `t ↦ ξ + t • v` where
`∀ u v, 0 < 1 + symC sd u v ξ ξ`, the 1st and 2nd jets of `modelFourCycleFlat` coincide
EXACTLY with those of `modelFourCycleFlatDistinct`! -/
theorem modelFourCycleFlat_hasJet2_eq_distinct {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (p : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (ξ v : HsHead s h)
    (hpos : ∀ u w, 0 < 1 + symC (flatSymData hl (s := s) (h := h) hJ p m) u w ξ ξ)
    {j : Jet2 (HsHead s h)}
    (hj : HasJet2At (fun t : ℝ => modelFourCycleFlatDistinct hl (s := s) (h := h) hJ p m (ξ + t • v)) j) :
    HasJet2At (fun t : ℝ => modelFourCycleFlat hl (s := s) (h := h) hJ p m (ξ + t • v))
      { c0 := modelFourCycleFlat hl (s := s) (h := h) hJ p m ξ, c1 := j.c1, c2 := j.c2 } := by
  let sd := flatSymData hl (s := s) (h := h) hJ p m
  have hcont : ∀ u w, Continuous (fun t : ℝ => 1 + symC sd u w (ξ + t • v) (ξ + t • v)) := fun u w => by
    have hpoly : (fun t : ℝ => 1 + symC sd u w (ξ + t • v) (ξ + t • v)) =
        fun t => (1 + symC sd u w ξ ξ) + 2 * symC sd u w ξ v * t + symC sd u w v v * (t * t) := funext fun t => by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        symC_symm sd u w v ξ]; ring
    rw [hpoly]; fun_prop
  have hev_pos : ∀ᶠ t : ℝ in 𝓝 0, ∀ u w, 0 < 1 + symC sd u w (ξ + t • v) (ξ + t • v) := by
    have hfin : ∀ u w, ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + symC sd u w (ξ + t • v) (ξ + t • v) := fun u w =>
      (hcont u w).continuousAt.eventually (Ioi_mem_nhds (by simpa using hpos u w))
    have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ u : Fin J₀ × Fin J, ∀ w : Fin J₀ × Fin J,
        0 < 1 + symC sd u w (ξ + t • v) (ξ + t • v) :=
      Filter.eventually_all.mpr fun u => Filter.eventually_all.mpr fun w => hfin u w
    exact hall
  have hconst : ∀ᶠ t : ℝ in 𝓝 0,
      modelFourCycleFlat hl (s := s) (h := h) hJ p m (ξ + t • v) -
        modelFourCycleFlatDistinct hl (s := s) (h := h) hJ p m (ξ + t • v) =
      (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h (oppCutConst hl hJ p m), hermCyclicProj_mem h _⟩ :=
    hev_pos.mono fun t ht => modelFourCycleFlat_sub_distinct_const hl hJ₀ hJ p m hm_cyc hm_rev hm1 (ξ + t • v) ht
  have hadd : ∀ᶠ t : ℝ in 𝓝 0,
      modelFourCycleFlat hl (s := s) (h := h) hJ p m (ξ + t • v) =
      modelFourCycleFlatDistinct hl (s := s) (h := h) hJ p m (ξ + t • v) +
        (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h (oppCutConst hl hJ p m), hermCyclicProj_mem h _⟩ :=
    hconst.mono fun t ht => (eq_add_of_sub_eq ht).trans (add_comm _ _)
  have hj_add := hj.add (HasJet2At.const ((HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h (oppCutConst hl hJ p m), hermCyclicProj_mem h _⟩))
  have hj_full := hj_add.congr_of_eventuallyEq hadd
  have hc0 : j.c0 + (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h (oppCutConst hl hJ p m), hermCyclicProj_mem h _⟩ =
      modelFourCycleFlat hl (s := s) (h := h) hJ p m ξ := by
    have h0 : modelFourCycleFlatDistinct hl (s := s) (h := h) hJ p m ξ = j.c0 := by simpa using hj.1
    rw [← h0]
    have hsub0 := modelFourCycleFlat_sub_distinct_const hl hJ₀ hJ p m hm_cyc hm_rev hm1 ξ hpos
    exact ((eq_add_of_sub_eq hsub0).trans (add_comm _ _)).symm
  simpa [Jet2.add, Jet2.const, hc0] using hj_full

end OppositeCutCancel

/-! ### Section 4: Zero-`J₀`-Loss Connected-Jet Contraction and Uniform Flat Hessian -/

section ConnectedJetContraction

/-! #### Part 4A: `HsK` Lipschitz Bounds for `hsKInvSqrt` / `hsKJet2InvSqrt` and `dressedHead4Jet2` -/

/-- Lipschitz continuity of `hsKJet2InvSqrt` on the ball `K * ‖c0‖ ≤ 1/4` and `‖c1‖, ‖c2‖ ≤ M`:
`hsKJet2Norm s (invSqrt A - invSqrt B) ≤ L * hsKJet2Norm s (A - B)` with explicit polynomial `L(K, M)`. -/
theorem hsKJet2_invSqrt_sub_le {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    {A B : HsKJet2 k} (hA : IsHsKJet2 s A) (hB : IsHsKJet2 s B)
    (hAsmall : hsKAlgConst lam s k * hsKNorm s A.c0 ≤ 1 / 4)
    (hBsmall : hsKAlgConst lam s k * hsKNorm s B.c0 ≤ 1 / 4)
    {M : ℝ} (hM : 0 ≤ M) (hAM : hsKJet2Norm s A ≤ M) (hBM : hsKJet2Norm s B ≤ M) :
    let K := hsKAlgConst lam s k
    hsKJet2Norm s ((hsKJet2InvSqrt hl A).sub (hsKJet2InvSqrt hl B)) ≤
      (4 * K + 300 * K ^ 8 * (1 + M) ^ 2) * hsKJet2Norm s (A.sub B) := by
  intro K
  have hK : 0 < K := hsKAlgConst_pos hl s k
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ hs1AlgConst lam s := by
      unfold hs1AlgConst
      have hBq : 1 ≤ qHermiteConst lam := by
        have h0 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) by
          have := (bohr_raw_radius_lt_wall hl).1; exact ⟨by linarith, by linarith⟩)
        simpa [orthoQHermite_zero] using h0
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 3) := one_le_pow₀ (by norm_num)
      nlinarith
    exact one_le_pow₀ h1
  have hgA := hsK_invSqrt_bound hl hs hA.1 hAsmall
  have hgB := hsK_invSqrt_bound hl hs hB.1 hBsmall
  have hd0 : hsKNorm s (fun j => hsKInvSqrt hl A.c0 j - hsKInvSqrt hl B.c0 j) ≤
      4 * K * hsKNorm s (fun j => A.c0 j - B.c0 j) :=
    (hsK_invSqrt_sub_le hl hs hA.1 hB.1 hAsmall hBsmall).trans
      (by nlinarith [hK, hsKNorm_nonneg s (fun j => A.c0 j - B.c0 j)])
  let gA := hsKInvSqrt hl A.c0; let gB := hsKInvSqrt hl B.c0
  let dg := fun j => gA j - gB j
  have hdg : IsHsK s dg := (hsK_sub s hgA.1 hgB.1).1
  have hdg_le : hsKNorm s dg ≤ 4 * K * hsKNorm s (fun j => A.c0 j - B.c0 j) := hd0
  have hAc1_le : hsKNorm s A.c1 ≤ M := by
    unfold hsKJet2Norm at hAM; linarith [hsKNorm_nonneg s A.c0, hsKNorm_nonneg s A.c2]
  have hBc1_le : hsKNorm s B.c1 ≤ M := by
    unfold hsKJet2Norm at hBM; linarith [hsKNorm_nonneg s B.c0, hsKNorm_nonneg s B.c2]
  have hBc2_le : hsKNorm s B.c2 ≤ M := by
    unfold hsKJet2Norm at hBM; linarith [hsKNorm_nonneg s B.c0, hsKNorm_nonneg s B.c1]
  -- Helper: `‖P₁ Q₁ - P₂ Q₂‖ ≤ K * ‖P₁ - P₂‖ * ‖Q₁‖ + K * ‖P₂‖ * ‖Q₁ - Q₂‖`
  have hbil : ∀ {d : ℕ} (A₁ A₂ B₁ B₂ : (Fin d → ℕ) → ℂ) (j : Fin d → ℕ),
      IsHsK s A₁ → IsHsK s A₂ → IsHsK s B₁ → IsHsK s B₂ →
      hsKMul hl A₁ B₁ j - hsKMul hl A₂ B₂ j =
        hsKMul hl (fun t => A₁ t - A₂ t) B₁ j + hsKMul hl A₂ (fun t => B₁ t - B₂ t) j := by
    intro d
    induction d with
    | zero => intro A₁ A₂ B₁ B₂ j _ _ _ _; simp only [hsKMul]; ring
    | succ r ihr =>
      intro A₁ A₂ B₁ B₂ j hA₁ hA₂ hB₁ hB₂
      let E := finConsNatEquiv r
      have hwt : ∀ (a : ℕ) (t : Fin r → ℕ), hsKWeight s (Fin.cons a t) = ((a : ℝ) + 1) ^ (2 * s) * hsKWeight s t := fun a t => by
        unfold hsKWeight; rw [Fin.prod_univ_succ]; simp
      have hslice : ∀ {X : (Fin (r + 1) → ℕ) → ℂ}, IsHsK s X → ∀ a, IsHsK s (fun t => X (Fin.cons a t)) := fun {X} hX a => by
        have hXp : Summable (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2)) := by
          have hrew : (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2)) =
              (fun n : Fin (r + 1) → ℕ => hsKWeight s n * ‖X n‖ ^ 2) ∘ E.symm := by
            funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
            change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖X (Fin.cons p.1 p.2)‖ ^ 2) =
              hsKWeight s (Fin.cons p.1 p.2) * ‖X (Fin.cons p.1 p.2)‖ ^ 2
            rw [hwt]; ring
          rw [hrew]; exact hX.comp_injective E.symm.injective
        have h1 := ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hXp).1 a
        exact (h1.mul_left (((a : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
          dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hterm_sum : ∀ {X Y : (Fin (r + 1) → ℕ) → ℂ}, IsHsK s X → IsHsK s Y →
          Summable (fun p : ℕ × ℕ => hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t))
            (fun i => j i.succ) * ((tripleQH hl p.1 p.2 (j 0) : ℝ) : ℂ)) := fun {X Y} hX hY => by
        have hBq := qHermiteConst_pos hl
        have hL1 : ∀ {Z : (Fin (r + 1) → ℕ) → ℂ}, IsHsK s Z → Summable (fun a : ℕ => hsKNorm s (fun t => Z (Fin.cons a t))) := fun {Z} hZ => by
          have hZsq : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => Z (Fin.cons a t))) := by
            have hZp : Summable (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖Z (Fin.cons p.1 p.2)‖ ^ 2)) := by
              have hrew : (fun p : ℕ × (Fin r → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖Z (Fin.cons p.1 p.2)‖ ^ 2)) =
                  (fun n : Fin (r + 1) → ℕ => hsKWeight s n * ‖Z n‖ ^ 2) ∘ E.symm := by
                funext p; dsimp only [Function.comp_apply, E, finConsNatEquiv]
                change ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖Z (Fin.cons p.1 p.2)‖ ^ 2) =
                  hsKWeight s (Fin.cons p.1 p.2) * ‖Z (Fin.cons p.1 p.2)‖ ^ 2
                rw [hwt]; ring
              rw [hrew]; exact hZ.comp_injective E.symm.injective
            exact ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hZp).2.congr
              fun a => by dsimp only; rw [tsum_mul_left]; rfl
          have hcs := tsum_mul_le_sqrt_mul_sqrt
            (a := fun a : ℕ => (((a : ℝ) + 1) ^ s)⁻¹) (b := fun a : ℕ => ((a : ℝ) + 1) ^ s * hsKNorm s (fun t => Z (Fin.cons a t)))
            (fun _ => by positivity) (fun _ => mul_nonneg (by positivity) (hsKNorm_nonneg s _))
            (tsum_inv_succ_sq_le_two.1.of_nonneg_of_le (fun _ => sq_nonneg _) fun a => by
              rw [inv_pow, ← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by omega)))
            (hZsq.congr fun a => by unfold hsKNorm; rw [mul_pow, ← pow_mul, mul_comm s 2, Real.sq_sqrt (hsKNormSq_nonneg s _)])
          exact hcs.1.congr fun a => by field_simp [(by positivity : (0 : ℝ) < ((a : ℝ) + 1) ^ s).ne']
        refine Summable.of_norm_bounded (((hL1 hX).mul_of_nonneg (hL1 hY) (fun _ => hsKNorm_nonneg s _) (fun _ => hsKNorm_nonneg s _)).mul_left
          (qHermiteConst lam * ((j 0 : ℝ) + 1) * hsKAlgConst lam s r)) fun p => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have htq : |tripleQH hl p.1 p.2 (j 0)| ≤ qHermiteConst lam * ((j 0 : ℝ) + 1) := by
          rw [tripleQH_comm23, tripleQH_comm12]; exact tripleQH_abs_le hl (j 0) p.1 p.2
        have hm_le : ‖hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t)) (fun i => j i.succ)‖ ≤
            hsKAlgConst lam s r * hsKNorm s (fun t => X (Fin.cons p.1 t)) * hsKNorm s (fun t => Y (Fin.cons p.2 t)) := by
          have h1 := hsK_mul hl hs (hslice hX p.1) (hslice hY p.2)
          have hpt : ‖hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t)) (fun i => j i.succ)‖ ≤
              hsKNorm s (hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t))) := by
            have hsq : ‖hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t)) (fun i => j i.succ)‖ ^ 2 ≤
                hsKNormSq s (hsKMul hl (fun t => X (Fin.cons p.1 t)) (fun t => Y (Fin.cons p.2 t))) :=
              (le_mul_of_one_le_left (sq_nonneg _) (hsKWeight_ge_one s _)).trans
                (h1.1.le_tsum (fun i => j i.succ) fun n _ => mul_nonneg (hsKWeight_pos s n).le (sq_nonneg _))
            exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
          exact hpt.trans h1.2
        calc _ ≤ (hsKAlgConst lam s r * hsKNorm s (fun t => X (Fin.cons p.1 t)) * hsKNorm s (fun t => Y (Fin.cons p.2 t))) *
                (qHermiteConst lam * ((j 0 : ℝ) + 1)) :=
              mul_le_mul hm_le htq (abs_nonneg _)
                (mul_nonneg (mul_nonneg (hsKAlgConst_pos hl s r).le (hsKNorm_nonneg s _)) (hsKNorm_nonneg s _))
          _ = _ := by ring
      simp only [hsKMul, qHermDiag]
      rw [← Summable.tsum_sub (hterm_sum hA₁ hB₁) (hterm_sum hA₂ hB₂),
        ← Summable.tsum_add (hterm_sum (hsK_sub s hA₁ hA₂).1 hB₁) (hterm_sum hA₂ (hsK_sub s hB₁ hB₂).1)]
      refine tsum_congr fun p => ?_
      rw [← sub_mul, ← add_mul, ihr _ _ _ _ _ (hslice hA₁ p.1) (hslice hA₂ p.1) (hslice hB₁ p.2) (hslice hB₂ p.2)]
  have hmul_sub : ∀ {P₁ P₂ Q₁ Q₂ : (Fin k → ℕ) → ℂ},
      IsHsK s P₁ → IsHsK s P₂ → IsHsK s Q₁ → IsHsK s Q₂ →
      hsKNorm s (fun j => hsKMul hl P₁ Q₁ j - hsKMul hl P₂ Q₂ j) ≤
        K * hsKNorm s (fun j => P₁ j - P₂ j) * hsKNorm s Q₁ +
        K * hsKNorm s P₂ * hsKNorm s (fun j => Q₁ j - Q₂ j) := fun {P₁ P₂ Q₁ Q₂} hP₁ hP₂ hQ₁ hQ₂ => by
    have hrew : (fun j => hsKMul hl P₁ Q₁ j - hsKMul hl P₂ Q₂ j) =
        fun j => hsKMul hl (fun l => P₁ l - P₂ l) Q₁ j + hsKMul hl P₂ (fun l => Q₁ l - Q₂ l) j :=
      funext fun j => hbil P₁ P₂ Q₁ Q₂ j hP₁ hP₂ hQ₁ hQ₂
    rw [hrew]
    have hm1 := hsK_mul hl hs (hsK_sub s hP₁ hP₂).1 hQ₁
    have hm2 := hsK_mul hl hs hP₂ (hsK_sub s hQ₁ hQ₂).1
    exact (hsK_add s hm1.1 hm2.1).2.trans (add_le_add hm1.2 hm2.2)
  -- Norms of `gA^2, gA^3, gA^5, gB^2, gB^3, gB^5` and their differences:
  have hgA2 := hsK_mul hl hs hgA.1 hgA.1
  have hgB2 := hsK_mul hl hs hgB.1 hgB.1
  have hgA3 := hsK_mul hl hs hgA.1 hgA2.1
  have hgB3 := hsK_mul hl hs hgB.1 hgB2.1
  have hgA5 := hsK_mul hl hs hgA2.1 hgA3.1
  have hgB5 := hsK_mul hl hs hgB2.1 hgB3.1
  have hnA2 : hsKNorm s (hsKMul hl gA gA) ≤ 4 * K := by
    calc _ ≤ K * hsKNorm s gA * hsKNorm s gA := hgA2.2
      _ ≤ K * 2 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hgA.2 hK.le) hgA.2 (hsKNorm_nonneg s _) (by positivity)
      _ = 4 * K := by ring
  have hnB2 : hsKNorm s (hsKMul hl gB gB) ≤ 4 * K := by
    calc _ ≤ K * hsKNorm s gB * hsKNorm s gB := hgB2.2
      _ ≤ K * 2 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hgB.2 hK.le) hgB.2 (hsKNorm_nonneg s _) (by positivity)
      _ = 4 * K := by ring
  have hnA3 : hsKNorm s (hsKMul hl gA (hsKMul hl gA gA)) ≤ 8 * K ^ 2 := by
    calc _ ≤ K * hsKNorm s gA * hsKNorm s (hsKMul hl gA gA) := hgA3.2
      _ ≤ K * 2 * (4 * K) := mul_le_mul (mul_le_mul_of_nonneg_left hgA.2 hK.le) hnA2 (hsKNorm_nonneg s _) (by positivity)
      _ = 8 * K ^ 2 := by ring
  have hnB3 : hsKNorm s (hsKMul hl gB (hsKMul hl gB gB)) ≤ 8 * K ^ 2 := by
    calc _ ≤ K * hsKNorm s gB * hsKNorm s (hsKMul hl gB gB) := hgB3.2
      _ ≤ K * 2 * (4 * K) := mul_le_mul (mul_le_mul_of_nonneg_left hgB.2 hK.le) hnB2 (hsKNorm_nonneg s _) (by positivity)
      _ = 8 * K ^ 2 := by ring
  have hnA5 : hsKNorm s (hsKMul hl (hsKMul hl gA gA) (hsKMul hl gA (hsKMul hl gA gA))) ≤ 32 * K ^ 4 := by
    calc _ ≤ K * hsKNorm s (hsKMul hl gA gA) * hsKNorm s (hsKMul hl gA (hsKMul hl gA gA)) := hgA5.2
      _ ≤ K * (4 * K) * (8 * K ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left hnA2 hK.le) hnA3 (hsKNorm_nonneg s _) (by positivity)
      _ = 32 * K ^ 4 := by ring
  have hd2 : hsKNorm s (fun j => hsKMul hl gA gA j - hsKMul hl gB gB j) ≤ 4 * K * hsKNorm s dg := by
    have h1 := hmul_sub hgA.1 hgB.1 hgA.1 hgB.1
    have h2 : K * hsKNorm s dg * hsKNorm s gA ≤ K * hsKNorm s dg * 2 :=
      mul_le_mul_of_nonneg_left hgA.2 (mul_nonneg hK.le (hsKNorm_nonneg s _))
    have h3 : K * hsKNorm s gB * hsKNorm s dg ≤ K * 2 * hsKNorm s dg :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgB.2 hK.le) (hsKNorm_nonneg s _)
    linarith
  have hd3 : hsKNorm s (fun j => hsKMul hl gA (hsKMul hl gA gA) j - hsKMul hl gB (hsKMul hl gB gB) j) ≤
      12 * K ^ 2 * hsKNorm s dg := by
    have h1 := hmul_sub hgA.1 hgB.1 hgA2.1 hgB2.1
    have h2 : K * hsKNorm s dg * hsKNorm s (hsKMul hl gA gA) ≤ K * hsKNorm s dg * (4 * K) :=
      mul_le_mul_of_nonneg_left hnA2 (mul_nonneg hK.le (hsKNorm_nonneg s _))
    have h3 : K * hsKNorm s gB * hsKNorm s (fun j => hsKMul hl gA gA j - hsKMul hl gB gB j) ≤
        K * 2 * (4 * K * hsKNorm s dg) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgB.2 hK.le) hd2 (hsKNorm_nonneg s _) (by positivity)
    linarith
  have hd5 : hsKNorm s (fun j => hsKMul hl (hsKMul hl gA gA) (hsKMul hl gA (hsKMul hl gA gA)) j -
        hsKMul hl (hsKMul hl gB gB) (hsKMul hl gB (hsKMul hl gB gB)) j) ≤
      80 * K ^ 4 * hsKNorm s dg := by
    have h1 := hmul_sub hgA2.1 hgB2.1 hgA3.1 hgB3.1
    have h2 : K * hsKNorm s (fun j => hsKMul hl gA gA j - hsKMul hl gB gB j) * hsKNorm s (hsKMul hl gA (hsKMul hl gA gA)) ≤
        K * (4 * K * hsKNorm s dg) * (8 * K ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd2 hK.le) hnA3 (hsKNorm_nonneg s _)
        (mul_nonneg hK.le (mul_nonneg (by positivity) (hsKNorm_nonneg s dg)))
    have h3 : K * hsKNorm s (hsKMul hl gB gB) * hsKNorm s (fun j => hsKMul hl gA (hsKMul hl gA gA) j - hsKMul hl gB (hsKMul hl gB gB) j) ≤
        K * (4 * K) * (12 * K ^ 2 * hsKNorm s dg) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnB2 hK.le) hd3 (hsKNorm_nonneg s _) (by positivity)
    linarith
  -- Bound differences of `c1`, `c2a`, `c2b`:
  let N0 := hsKNorm s (fun j => A.c0 j - B.c0 j)
  let N1 := hsKNorm s (fun j => A.c1 j - B.c1 j)
  let N2 := hsKNorm s (fun j => A.c2 j - B.c2 j)
  have hN0 : 0 ≤ N0 := hsKNorm_nonneg s _
  have hN1 : 0 ≤ N1 := hsKNorm_nonneg s _
  have hN2 : 0 ≤ N2 := hsKNorm_nonneg s _
  have hJetN : hsKJet2Norm s (A.sub B) = N0 + N1 + N2 := rfl
  have hc1_diff : hsKNorm s (fun j => (hsKJet2InvSqrt hl A).c1 j - (hsKJet2InvSqrt hl B).c1 j) ≤
      24 * K ^ 4 * M * N0 + 4 * K ^ 3 * N1 := by
    have hrew : (fun j => (hsKJet2InvSqrt hl A).c1 j - (hsKJet2InvSqrt hl B).c1 j) =
        fun j => ((-(1 / 2 : ℝ) : ℂ)) * (hsKMul hl (hsKMul hl gA (hsKMul hl gA gA)) A.c1 j -
          hsKMul hl (hsKMul hl gB (hsKMul hl gB gB)) B.c1 j) := by
      funext j; simp only [hsKJet2InvSqrt]; ring
    rw [hrew, (hsK_smul s _ (hsK_sub s (hsK_mul hl hs hgA3.1 hA.2.1).1 (hsK_mul hl hs hgB3.1 hB.2.1).1).1).2,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hm := hmul_sub hgA3.1 hgB3.1 hA.2.1 hB.2.1
    have h1 : K * hsKNorm s (fun j => hsKMul hl gA (hsKMul hl gA gA) j - hsKMul hl gB (hsKMul hl gB gB) j) * hsKNorm s A.c1 ≤
        K * (12 * K ^ 2 * (4 * K * N0)) * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hd3.trans (mul_le_mul_of_nonneg_left hdg_le (by positivity))) hK.le)
        hAc1_le (hsKNorm_nonneg s _) (by positivity)
    have h2 : K * hsKNorm s (hsKMul hl gB (hsKMul hl gB gB)) * N1 ≤ K * (8 * K ^ 2) * N1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnB3 hK.le) hN1
    nlinarith
  have hc2a_diff : hsKNorm s (fun j => ((3 / 8 : ℝ) : ℂ) * hsKMul hl (hsKMul hl (hsKMul hl gA gA) (hsKMul hl gA (hsKMul hl gA gA))) (hsKMul hl A.c1 A.c1) j -
        ((3 / 8 : ℝ) : ℂ) * hsKMul hl (hsKMul hl (hsKMul hl gB gB) (hsKMul hl gB (hsKMul hl gB gB))) (hsKMul hl B.c1 B.c1) j) ≤
      120 * K ^ 7 * M ^ 2 * N0 + 24 * K ^ 6 * M * N1 := by
    have hAc1sq := hsK_mul hl hs hA.2.1 hA.2.1
    have hBc1sq := hsK_mul hl hs hB.2.1 hB.2.1
    have hnAsq : hsKNorm s (hsKMul hl A.c1 A.c1) ≤ K * M ^ 2 := by
      calc _ ≤ K * hsKNorm s A.c1 * hsKNorm s A.c1 := hAc1sq.2
        _ ≤ K * M * M := mul_le_mul (mul_le_mul_of_nonneg_left hAc1_le hK.le) hAc1_le (hsKNorm_nonneg s _) (by positivity)
        _ = K * M ^ 2 := by ring
    have hdsq : hsKNorm s (fun j => hsKMul hl A.c1 A.c1 j - hsKMul hl B.c1 B.c1 j) ≤ 2 * K * M * N1 := by
      have hm := hmul_sub hA.2.1 hB.2.1 hA.2.1 hB.2.1
      have h1 : K * N1 * hsKNorm s A.c1 ≤ K * N1 * M := mul_le_mul_of_nonneg_left hAc1_le (by positivity)
      have h2 : K * hsKNorm s B.c1 * N1 ≤ K * M * N1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBc1_le hK.le) hN1
      linarith
    have hrew : (fun j => ((3 / 8 : ℝ) : ℂ) * hsKMul hl (hsKMul hl (hsKMul hl gA gA) (hsKMul hl gA (hsKMul hl gA gA))) (hsKMul hl A.c1 A.c1) j -
        ((3 / 8 : ℝ) : ℂ) * hsKMul hl (hsKMul hl (hsKMul hl gB gB) (hsKMul hl gB (hsKMul hl gB gB))) (hsKMul hl B.c1 B.c1) j) =
        fun j => ((3 / 8 : ℝ) : ℂ) * (hsKMul hl (hsKMul hl (hsKMul hl gA gA) (hsKMul hl gA (hsKMul hl gA gA))) (hsKMul hl A.c1 A.c1) j -
          hsKMul hl (hsKMul hl (hsKMul hl gB gB) (hsKMul hl gB (hsKMul hl gB gB))) (hsKMul hl B.c1 B.c1) j) := by
      funext j; ring
    rw [hrew, (hsK_smul s _ (hsK_sub s (hsK_mul hl hs hgA5.1 hAc1sq.1).1 (hsK_mul hl hs hgB5.1 hBc1sq.1).1).1).2,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    have hm := hmul_sub hgA5.1 hgB5.1 hAc1sq.1 hBc1sq.1
    have h1 : K * hsKNorm s (fun j => hsKMul hl (hsKMul hl gA gA) (hsKMul hl gA (hsKMul hl gA gA)) j -
          hsKMul hl (hsKMul hl gB gB) (hsKMul hl gB (hsKMul hl gB gB)) j) * hsKNorm s (hsKMul hl A.c1 A.c1) ≤
        K * (80 * K ^ 4 * (4 * K * N0)) * (K * M ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hd5.trans (mul_le_mul_of_nonneg_left hdg_le (by positivity))) hK.le)
        hnAsq (hsKNorm_nonneg s _) (by positivity)
    have h2 : K * hsKNorm s (hsKMul hl (hsKMul hl gB gB) (hsKMul hl gB (hsKMul hl gB gB))) *
          hsKNorm s (fun j => hsKMul hl A.c1 A.c1 j - hsKMul hl B.c1 B.c1 j) ≤
        K * (32 * K ^ 4) * (2 * K * M * N1) := by
      have hnB5 : hsKNorm s (hsKMul hl (hsKMul hl gB gB) (hsKMul hl gB (hsKMul hl gB gB))) ≤ 32 * K ^ 4 := by
        calc _ ≤ K * hsKNorm s (hsKMul hl gB gB) * hsKNorm s (hsKMul hl gB (hsKMul hl gB gB)) := hgB5.2
          _ ≤ K * (4 * K) * (8 * K ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left hnB2 hK.le) hnB3 (hsKNorm_nonneg s _) (by positivity)
          _ = 32 * K ^ 4 := by ring
      exact mul_le_mul (mul_le_mul_of_nonneg_left hnB5 hK.le) hdsq (hsKNorm_nonneg s _) (by positivity)
    nlinarith
  have hc2b_diff : hsKNorm s (fun j => ((1 / 2 : ℝ) : ℂ) * hsKMul hl (hsKMul hl gA (hsKMul hl gA gA)) A.c2 j -
        ((1 / 2 : ℝ) : ℂ) * hsKMul hl (hsKMul hl gB (hsKMul hl gB gB)) B.c2 j) ≤
      24 * K ^ 4 * M * N0 + 4 * K ^ 3 * N2 := by
    have hAc2_le : hsKNorm s A.c2 ≤ M := by
      unfold hsKJet2Norm at hAM; linarith [hsKNorm_nonneg s A.c0, hsKNorm_nonneg s A.c1]
    have hrew : (fun j => ((1 / 2 : ℝ) : ℂ) * hsKMul hl (hsKMul hl gA (hsKMul hl gA gA)) A.c2 j -
        ((1 / 2 : ℝ) : ℂ) * hsKMul hl (hsKMul hl gB (hsKMul hl gB gB)) B.c2 j) =
        fun j => ((1 / 2 : ℝ) : ℂ) * (hsKMul hl (hsKMul hl gA (hsKMul hl gA gA)) A.c2 j -
          hsKMul hl (hsKMul hl gB (hsKMul hl gB gB)) B.c2 j) := by funext j; ring
    rw [hrew, (hsK_smul s _ (hsK_sub s (hsK_mul hl hs hgA3.1 hA.2.2).1 (hsK_mul hl hs hgB3.1 hB.2.2).1).1).2,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hm := hmul_sub hgA3.1 hgB3.1 hA.2.2 hB.2.2
    have h1 : K * hsKNorm s (fun j => hsKMul hl gA (hsKMul hl gA gA) j - hsKMul hl gB (hsKMul hl gB gB) j) * hsKNorm s A.c2 ≤
        K * (12 * K ^ 2 * (4 * K * N0)) * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hd3.trans (mul_le_mul_of_nonneg_left hdg_le (by positivity))) hK.le)
        hAc2_le (hsKNorm_nonneg s _) (by positivity)
    have h2 : K * hsKNorm s (hsKMul hl gB (hsKMul hl gB gB)) * N2 ≤ K * (8 * K ^ 2) * N2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnB3 hK.le) hN2
    nlinarith
  have hc2_diff : hsKNorm s (fun j => (hsKJet2InvSqrt hl A).c2 j - (hsKJet2InvSqrt hl B).c2 j) ≤
      (120 * K ^ 7 * M ^ 2 + 24 * K ^ 4 * M) * N0 + 24 * K ^ 6 * M * N1 + 4 * K ^ 3 * N2 := by
    have hrew : (fun j => (hsKJet2InvSqrt hl A).c2 j - (hsKJet2InvSqrt hl B).c2 j) =
        fun j => (((3 / 8 : ℝ) : ℂ) * hsKMul hl (hsKMul hl (hsKMul hl gA gA) (hsKMul hl gA (hsKMul hl gA gA))) (hsKMul hl A.c1 A.c1) j -
          ((3 / 8 : ℝ) : ℂ) * hsKMul hl (hsKMul hl (hsKMul hl gB gB) (hsKMul hl gB (hsKMul hl gB gB))) (hsKMul hl B.c1 B.c1) j) -
        (((1 / 2 : ℝ) : ℂ) * hsKMul hl (hsKMul hl gA (hsKMul hl gA gA)) A.c2 j -
          ((1 / 2 : ℝ) : ℂ) * hsKMul hl (hsKMul hl gB (hsKMul hl gB gB)) B.c2 j) := by
      funext j; simp only [hsKJet2InvSqrt]; ring
    rw [hrew]
    have hAc1sq := hsK_mul hl hs hA.2.1 hA.2.1; have hBc1sq := hsK_mul hl hs hB.2.1 hB.2.1
    have hsub := hsK_sub s
      (hsK_sub s (hsK_smul s ((3 / 8 : ℝ) : ℂ) (hsK_mul hl hs hgA5.1 hAc1sq.1).1).1
        (hsK_smul s ((3 / 8 : ℝ) : ℂ) (hsK_mul hl hs hgB5.1 hBc1sq.1).1).1).1
      (hsK_sub s (hsK_smul s ((1 / 2 : ℝ) : ℂ) (hsK_mul hl hs hgA3.1 hA.2.2).1).1
        (hsK_smul s ((1 / 2 : ℝ) : ℂ) (hsK_mul hl hs hgB3.1 hB.2.2).1).1).1
    linarith [hsub.2, hc2a_diff, hc2b_diff]
  unfold hsKJet2Norm Jet2.sub
  have hK3 : K ^ 3 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK4 : K ^ 4 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK6 : K ^ 6 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK7 : K ^ 7 ≤ K ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
  have hM1 : M ≤ (1 + M) ^ 2 := by nlinarith
  have hM2 : M ^ 2 ≤ (1 + M) ^ 2 := by nlinarith
  have h1le : (1 : ℝ) ≤ (1 + M) ^ 2 := by nlinarith
  have hK8_nn : 0 ≤ K ^ 8 := by positivity
  have h1M_nn : 0 ≤ (1 + M) ^ 2 := by positivity
  have hcN0 : 4 * K + 24 * K ^ 4 * M + 120 * K ^ 7 * M ^ 2 + 24 * K ^ 4 * M ≤ 4 * K + 300 * K ^ 8 * (1 + M) ^ 2 := by
    have ha : K ^ 4 * M ≤ K ^ 8 * (1 + M) ^ 2 := mul_le_mul hK4 hM1 hM hK8_nn
    have hb : K ^ 7 * M ^ 2 ≤ K ^ 8 * (1 + M) ^ 2 := mul_le_mul hK7 hM2 (sq_nonneg M) hK8_nn
    nlinarith
  have hcN1 : 4 * K ^ 3 + 24 * K ^ 6 * M ≤ 4 * K + 300 * K ^ 8 * (1 + M) ^ 2 := by
    have ha : K ^ 3 * 1 ≤ K ^ 8 * (1 + M) ^ 2 := mul_le_mul hK3 h1le zero_le_one hK8_nn
    have hb : K ^ 6 * M ≤ K ^ 8 * (1 + M) ^ 2 := mul_le_mul hK6 hM1 hM hK8_nn
    nlinarith
  have hcN2 : 4 * K ^ 3 ≤ 4 * K + 300 * K ^ 8 * (1 + M) ^ 2 := by
    have ha : K ^ 3 * 1 ≤ K ^ 8 * (1 + M) ^ 2 := mul_le_mul hK3 h1le zero_le_one hK8_nn
    nlinarith
  have htot : 4 * K * N0 + (24 * K ^ 4 * M * N0 + 4 * K ^ 3 * N1) +
      ((120 * K ^ 7 * M ^ 2 + 24 * K ^ 4 * M) * N0 + 24 * K ^ 6 * M * N1 + 4 * K ^ 3 * N2) ≤
      (4 * K + 300 * K ^ 8 * (1 + M) ^ 2) * (N0 + N1 + N2) := by
    have h0 := mul_le_mul_of_nonneg_right hcN0 hN0
    have h1 := mul_le_mul_of_nonneg_right hcN1 hN1
    have h2 := mul_le_mul_of_nonneg_right hcN2 hN2
    linarith
  have hsum : hsKNorm s (fun j => (hsKJet2InvSqrt hl A).c0 j - (hsKJet2InvSqrt hl B).c0 j) +
      hsKNorm s (fun j => (hsKJet2InvSqrt hl A).c1 j - (hsKJet2InvSqrt hl B).c1 j) +
      hsKNorm s (fun j => (hsKJet2InvSqrt hl A).c2 j - (hsKJet2InvSqrt hl B).c2 j) ≤
      4 * K * N0 + (24 * K ^ 4 * M * N0 + 4 * K ^ 3 * N1) +
      ((120 * K ^ 7 * M ^ 2 + 24 * K ^ 4 * M) * N0 + 24 * K ^ 6 * M * N1 + 4 * K ^ 3 * N2) := by
    have hd0' : hsKNorm s (fun j => (hsKJet2InvSqrt hl A).c0 j - (hsKJet2InvSqrt hl B).c0 j) ≤ 4 * K * N0 := hd0
    linarith [hd0', hc1_diff, hc2_diff]
  exact hsum.trans htot

/-- Exact `HsK s 4` representation of the four-edge dressing kernel
`G(y₀, y₁) G(y₁, y₂) G(y₂, y₃) G(y₃, y₀)`. -/
def gKernel4HsK {lam : ℝ} (hl : 0 < lam) : (Fin 4 → ℕ) → ℂ :=
  let G2 := chebRepToHsK hl (nativeG_chebRep hl)
  hsKMul hl
    (hsKMul hl (hsKPullback hl (![0, 1] : Fin 2 → Fin 4) G2)
               (hsKPullback hl (![1, 2] : Fin 2 → Fin 4) G2))
    (hsKMul hl (hsKPullback hl (![2, 3] : Fin 2 → Fin 4) G2)
               (hsKPullback hl (![3, 0] : Fin 2 → Fin 4) G2))

theorem gKernel4HsK_spec {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ M_G4 : ℝ, 0 < M_G4 ∧
      IsHsK s (gKernel4HsK hl) ∧ hsKNorm s (gKernel4HsK hl) ≤ M_G4 ∧
      ∀ ys : Fin 4 → ℝ, (∀ j, ys j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam (gKernel4HsK hl) ys =
          ((nativeGKernel lam (ys 0) (ys 1) * nativeGKernel lam (ys 1) (ys 2) *
            nativeGKernel lam (ys 2) (ys 3) * nativeGKernel lam (ys 3) (ys 0) : ℝ) : ℂ) := by
  let G2 := chebRepToHsK hl (nativeG_chebRep hl)
  have hG2 := chebRep_to_hsK hl s (nativeG_chebRep hl)
  have hp01 := hsK_pullback_bound hl hs (![0, 1] : Fin 2 → Fin 4) hG2.1
  have hp12 := hsK_pullback_bound hl hs (![1, 2] : Fin 2 → Fin 4) hG2.1
  have hp23 := hsK_pullback_bound hl hs (![2, 3] : Fin 2 → Fin 4) hG2.1
  have hp30 := hsK_pullback_bound hl hs (![3, 0] : Fin 2 → Fin 4) hG2.1
  have hm1 := hsK_mul hl hs hp01.1 hp12.1
  have hm2 := hsK_mul hl hs hp23.1 hp30.1
  have hm := hsK_mul hl hs hm1.1 hm2.1
  refine ⟨hsKNorm s (gKernel4HsK hl) + 1, by linarith [hsKNorm_nonneg s (gKernel4HsK hl)],
    hm.1, by linarith, fun ys hys => ?_⟩
  unfold gKernel4HsK; dsimp only
  rw [hsKEval_mul hl hs hm1.1 hm2.1 hys, hsKEval_mul hl hs hp01.1 hp12.1 hys, hsKEval_mul hl hs hp23.1 hp30.1 hys,
    hsKEval_pullback hl hs _ hG2.1 hys, hsKEval_pullback hl hs _ hG2.1 hys,
    hsKEval_pullback hl hs _ hG2.1 hys, hsKEval_pullback hl hs _ hG2.1 hys,
    hG2.2.2 _ (fun j => hys _), hG2.2.2 _ (fun j => hys _),
    hG2.2.2 _ (fun j => hys _), hG2.2.2 _ (fun j => hys _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  push_cast; ring

/-- Exact `HsK s 4` representation of `cellDressedTensor hl hJ ξ`. -/
def dressedHead4HsK {lam : ℝ} (hl : 0 < lam) {h : ℕ} (ξ : HeadIdx4 h → ℂ) : (Fin 4 → ℕ) → ℂ :=
  hsKMul hl (gKernel4HsK hl) (head4ToHsK ξ)

theorem dressedHead4HsK_spec {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C_dress : ℝ, 0 < C_dress ∧
      ∀ {h : ℕ} (ξ : HeadIdx4 h → ℂ),
        IsHsK s (dressedHead4HsK hl ξ) ∧
        hsKNorm s (dressedHead4HsK hl ξ) ≤ C_dress * hsNorm s ξ ∧
        ∀ {J₀ J : ℕ} (hJ : 0 < J) (u₁ u₂ u₃ u₄ : Fin J₀ × Fin J),
          hsKEval lam (dressedHead4HsK hl ξ)
            ![newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2, newCellRep hl hJ u₄.2] =
          cellDressedTensor hl hJ ξ u₁ u₂ u₃ u₄ := by
  obtain ⟨M_G4, hMG4, hG4_is, hG4_le, hG4_ev⟩ := gKernel4HsK_spec hl hs
  refine ⟨hsKAlgConst lam s 4 * M_G4, mul_pos (hsKAlgConst_pos hl s 4) hMG4, fun {h} ξ => ?_⟩
  have hξ := head4ToHsK_hsK s ξ
  have hm := hsK_mul hl hs hG4_is hξ.1
  refine ⟨hm.1, ?_, fun {J₀ J} hJ u₁ u₂ u₃ u₄ => ?_⟩
  · calc hsKNorm s (dressedHead4HsK hl ξ)
        ≤ hsKAlgConst lam s 4 * hsKNorm s (gKernel4HsK hl) * hsKNorm s (head4ToHsK ξ) := hm.2
      _ ≤ hsKAlgConst lam s 4 * M_G4 * hsNorm s ξ := by
          rw [hξ.2]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG4_le (hsKAlgConst_pos hl s 4).le) (hsNorm_nonneg s ξ)
  · let ys : Fin 4 → ℝ := ![newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2, newCellRep hl hJ u₄.2]
    have hys : ∀ j : Fin 4, ys j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> exact newCellRep_mem hl hJ _
    unfold dressedHead4HsK
    rw [hsKEval_mul hl hs hG4_is hξ.1 hys, hG4_ev ys hys, hsKEval_head4ToHsK]
    unfold cellDressedTensor profileVal orthoBasis4
    simp only [ys, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.prod_univ_four, Complex.ofReal_mul]

/-- Linear `HsKJet2 4` representation of `t ↦ cellDressedTensor hl hJ (ξ + t • v).toSub.val`. -/
def dressedHead4Jet2 {lam : ℝ} (hl : 0 < lam) {s h : ℕ} (ξ v : HsHead s h) : HsKJet2 4 :=
  ⟨dressedHead4HsK hl ξ.toSub.val, dressedHead4HsK hl v.toSub.val, fun _ => 0⟩

theorem dressedHead4Jet2_spec {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C_dress : ℝ, 0 < C_dress ∧
      ∀ {h : ℕ} (ξ v : HsHead s h),
        IsHsKJet2 s (dressedHead4Jet2 hl ξ v) ∧
        hsKJet2Norm s (dressedHead4Jet2 hl ξ v) ≤ C_dress * (‖ξ‖ + ‖v‖) ∧
        ∀ {J₀ J : ℕ} (hJ : 0 < J) (u₁ u₂ u₃ u₄ : Fin J₀ × Fin J),
          HasJet2At (fun t : ℝ => cellDressedTensor hl hJ (ξ + t • v).toSub.val u₁ u₂ u₃ u₄)
            (hsKJet2Eval lam (dressedHead4Jet2 hl ξ v)
              ![newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2, newCellRep hl hJ u₄.2]) := by
  obtain ⟨C_dress, hCd, hspec⟩ := dressedHead4HsK_spec hl hs
  refine ⟨C_dress, hCd, fun {h} ξ v => ?_⟩
  have hξ := hspec ξ.toSub.val
  have hv := hspec v.toSub.val
  refine ⟨⟨hξ.1, hv.1, (hsKNorm_zero s 4).1⟩, ?_, fun {J₀ J} hJ u₁ u₂ u₃ u₄ => ?_⟩
  · unfold hsKJet2Norm dressedHead4Jet2; dsimp only
    have hz0 : hsKNorm s (fun _ : Fin 4 → ℕ => (0 : ℂ)) = 0 := (hsKNorm_zero s 4).2
    rw [hz0, add_zero]
    have hnξ : hsNorm s ξ.toSub.val = ‖ξ‖ := rfl
    have hnv : hsNorm s v.toSub.val = ‖v‖ := rfl
    have h1 := hξ.2.1; have h2 := hv.2.1; rw [hnξ] at h1; rw [hnv] at h2; rw [mul_add]; linarith
  · have hfun : (fun t : ℝ => cellDressedTensor hl hJ (ξ + t • v).toSub.val u₁ u₂ u₃ u₄) =
        fun t : ℝ => cellDressedTensor hl hJ ξ.toSub.val u₁ u₂ u₃ u₄ +
          t • cellDressedTensor hl hJ v.toSub.val u₁ u₂ u₃ u₄ := funext fun t => by
      rw [HsHead.add_toSub, Submodule.coe_add, cellDressedTensor_add,
        HsHead.smul_toSub, Submodule.coe_smul, cellDressedTensor_smul_real, Complex.real_smul]
    rw [hfun]
    have hj := HasJet2At.linear
      (cellDressedTensor hl hJ ξ.toSub.val u₁ u₂ u₃ u₄)
      (cellDressedTensor hl hJ v.toSub.val u₁ u₂ u₃ u₄)
    have hjet_eq : Jet2.linear (cellDressedTensor hl hJ ξ.toSub.val u₁ u₂ u₃ u₄)
        (cellDressedTensor hl hJ v.toSub.val u₁ u₂ u₃ u₄) =
        hsKJet2Eval lam (dressedHead4Jet2 hl ξ v)
          ![newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2, newCellRep hl hJ u₄.2] := by
      ext
      · simp [Jet2.linear, hsKJet2Eval, dressedHead4Jet2, hξ.2.2]
      · simp [Jet2.linear, hsKJet2Eval, dressedHead4Jet2, hv.2.2]
      · simp [Jet2.linear, hsKJet2Eval, dressedHead4Jet2, hsKEval]
    rwa [← hjet_eq]

/-! #### Part 4B: Kreweras Indexing, `cumulantProdFlatCent` in `HsK`, and Zero-`J₀`-Loss `flatCactusProd` Discrepancy -/

/-- Number of Kreweras blocks of `T : RootedCactus (k + 1)`. -/
def krewLen {k : ℕ} (T : RootedCactus (k + 1)) : ℕ :=
  (krewerasBlocks T).length

theorem krewLen_pos {k : ℕ} (T : RootedCactus (k + 1)) : 0 < krewLen T := by
  unfold krewLen krewerasBlocks; simp

theorem krewLen_le {k : ℕ} (T : RootedCactus (k + 1)) : krewLen T ≤ k + 1 :=
  krewerasBlocks_length_le_n T

/-- Unique Kreweras block index `krewIdx T i : Fin (krewLen T)` containing `i : Fin (k + 1)`. -/
def krewIdx {k : ℕ} (T : RootedCactus (k + 1)) (i : Fin (k + 1)) : Fin (krewLen T) := by
  have hex : ∃ c : Fin (krewLen T), i ∈ (krewerasBlocks T)[c.val]'(c.isLt) := by
    obtain ⟨B, hB, hiB⟩ := (krewerasBlocksCore_spec T).2.2.2.1 i
    obtain ⟨c, hc, hce⟩ := List.getElem_of_mem hB
    exact ⟨⟨c, hc⟩, hce ▸ hiB⟩
  exact Classical.choose hex

theorem mem_krewIdx {k : ℕ} (T : RootedCactus (k + 1)) (i : Fin (k + 1)) :
    i ∈ (krewerasBlocks T)[(krewIdx T i).val]'((krewIdx T i).isLt) :=
  Classical.choose_spec (show ∃ c : Fin (krewLen T), i ∈ (krewerasBlocks T)[c.val]'(c.isLt) by
    obtain ⟨B, hB, hiB⟩ := (krewerasBlocksCore_spec T).2.2.2.1 i
    obtain ⟨c, hc, hce⟩ := List.getElem_of_mem hB
    exact ⟨⟨c, hc⟩, hce ▸ hiB⟩)

theorem krewIdx_unique {k : ℕ} (T : RootedCactus (k + 1)) {i : Fin (k + 1)} {c : Fin (krewLen T)}
    (hi : i ∈ (krewerasBlocks T)[c.val]'(c.isLt)) : krewIdx T i = c := by
  by_contra hne
  have h1 := mem_krewIdx T i
  have hdisj := List.pairwise_iff_getElem.mp (krewerasBlocksCore_spec T).2.2.1
  have hne_val : (krewIdx T i).val ≠ c.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · exact Finset.disjoint_left.mp (hdisj _ _ (krewIdx T i).isLt c.isLt hlt) h1 hi
  · exact Finset.disjoint_left.mp (hdisj _ _ c.isLt (krewIdx T i).isLt hgt) hi h1

theorem krewIdx_eq_iff {k : ℕ} (T : RootedCactus (k + 1)) (i j : Fin (k + 1)) :
    krewIdx T i = krewIdx T j ↔ SameKreweras T i j := by
  constructor
  · intro heq
    refine ⟨(krewerasBlocks T)[(krewIdx T i).val]'((krewIdx T i).isLt), List.getElem_mem _,
      mem_krewIdx T i, heq ▸ mem_krewIdx T j⟩
  · rintro ⟨B, hB, hiB, hjB⟩
    obtain ⟨c, hc, hce⟩ := List.getElem_of_mem hB
    rw [krewIdx_unique T (c := ⟨c, hc⟩) (hce ▸ hiB), krewIdx_unique T (c := ⟨c, hc⟩) (hce ▸ hjB)]

/-- Representative element `krewRep T c : Fin (k + 1)` inside the `c`-th Kreweras block. -/
def krewRep {k : ℕ} (T : RootedCactus (k + 1)) (c : Fin (krewLen T)) : Fin (k + 1) :=
  Classical.choose (show ((krewerasBlocks T)[c.val]'(c.isLt)).Nonempty by
    have hB : (krewerasBlocks T)[c.val]'(c.isLt) ∈ krewerasBlocks T := List.getElem_mem _
    rcases List.mem_append.mp hB with hc | hr
    · exact (krewerasBlocksCore_spec T).1 _ hc
    · rw [List.mem_singleton.mp hr]; exact ⟨0, zero_mem_rightSpineSet_loc T⟩)

theorem krewRep_mem {k : ℕ} (T : RootedCactus (k + 1)) (c : Fin (krewLen T)) :
    krewRep T c ∈ (krewerasBlocks T)[c.val]'(c.isLt) :=
  Classical.choose_spec _

theorem krewIdx_krewRep {k : ℕ} (T : RootedCactus (k + 1)) (c : Fin (krewLen T)) :
    krewIdx T (krewRep T c) = c :=
  krewIdx_unique T (krewRep_mem T c)

/-- On any Kreweras-constant tuple `zs ∘ krewIdx T`, the Kreweras weight product equals `∏ c, p (zs c)`. -/
theorem krewerasWeight_prod_comp_krewIdx {k J₀ J : ℕ} (p : Fin J₀ × Fin J → ℝ)
    (T : RootedCactus (k + 1)) (zs : Fin (krewLen T) → Fin J₀ × Fin J) :
    ((krewerasBlocks T).map fun B => krewerasBlockWeight p (zs ∘ krewIdx T) B).prod =
      ∏ c : Fin (krewLen T), ((p (zs c) : ℝ) : ℂ) := by
  have hlist : ∀ (L : List (Finset (Fin (k + 1)))) (f : Finset (Fin (k + 1)) → ℂ),
      (L.map f).prod = ∏ c : Fin L.length, f (L[c.val]'(c.isLt)) := by
    intro L f; induction L with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.map_cons, List.prod_cons, Fin.prod_univ_succ, List.length_cons,
        List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
      rw [ih]
  rw [hlist (krewerasBlocks T) (fun B => krewerasBlockWeight p (zs ∘ krewIdx T) B)]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [krewerasBlockWeight_const_eq p (zs ∘ krewIdx T) (krewRep T c) (krewRep_mem T c),
    Function.comp_apply, krewIdx_krewRep T c, if_pos]
  intro y hy; simp only [Function.comp_apply, krewIdx_unique T hy]

/-- Conversely, if the Kreweras weight product at `xs` is nonzero, then `xs = (xs ∘ krewRep T) ∘ krewIdx T`. -/
theorem eq_comp_krewIdx_of_krewerasWeight_ne_zero {k J₀ J : ℕ} {p : Fin J₀ × Fin J → ℝ}
    {T : RootedCactus (k + 1)} {xs : Fin (k + 1) → Fin J₀ × Fin J}
    (hne : ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod ≠ 0) :
    xs = (fun c => xs (krewRep T c)) ∘ krewIdx T := by
  funext i; simp only [Function.comp_apply]
  let c := krewIdx T i
  have hBmem : (krewerasBlocks T)[c.val]'(c.isLt) ∈ krewerasBlocks T := List.getElem_mem _
  have hBn0 : krewerasBlockWeight p xs ((krewerasBlocks T)[c.val]'(c.isLt)) ≠ 0 := fun h0 =>
    hne (List.prod_eq_zero (List.mem_map.mpr ⟨_, hBmem, h0⟩))
  rw [krewerasBlockWeight_const_eq p xs (krewRep T c) (krewRep_mem T c)] at hBn0
  by_cases hall : ∀ y ∈ (krewerasBlocks T)[c.val]'(c.isLt), xs y = xs (krewRep T c)
  · exact hall i (mem_krewIdx T i)
  · rw [if_neg hall] at hBn0; exact (hBn0 rfl).elim

/-- Centroid flat-`κ₂` block cumulant: `1` for `r = 2`, else `nativeCumulantCentroid hl hJ₀ r`. -/
def blockCumulantFlatCent {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (r : ℕ) (αs : Fin r → Fin J₀) : ℂ :=
  if r = 2 then 1 else nativeCumulantCentroid hl hJ₀ r αs

/-- Centroid flat-`κ₂` product over all blocks of `T : RootedCactus (k + 1)`. -/
def cumulantProdFlatCent {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (T : RootedCactus (k + 1)) (αs : Fin (k + 1) → Fin J₀) : ℂ :=
  ∏ A ∈ cactusBlockSet T, blockCumulantFlatCent hl hJ₀ A.card (outerBlockLabels A αs)

/-- Exact `HsK s (krewLen T)` representation of `cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)`. -/
def blockCumulantFlatHsK {lam : ℝ} (hl : 0 < lam) {k : ℕ} (T : RootedCactus (k + 1))
    (A : Finset (Fin (k + 1))) : (Fin (krewLen T) → ℕ) → ℂ :=
  if A.card = 2 then hsKConst 1
  else if A.card = 0 then hsKConst 0
  else hsKPullback hl (fun j : Fin A.card => krewIdx T (outerIdx A j))
    (chebRepToHsK hl (nativeQCumulant_chebRep hl A.card))

def cumulantProdFlatHsK {lam : ℝ} (hl : 0 < lam) {k : ℕ} (T : RootedCactus (k + 1)) :
    (Fin (krewLen T) → ℕ) → ℂ :=
  (cactusBlockSet T).toList.foldr (fun A acc => hsKMul hl (blockCumulantFlatHsK hl T A) acc) (hsKConst 1)

theorem cumulantProdFlatHsK_spec {lam : ℝ} (hl : 0 < lam) {s k : ℕ} (hs : 3 ≤ s)
    (T : RootedCactus (k + 1)) :
    ∃ M_T : ℝ, 0 < M_T ∧
      IsHsK s (cumulantProdFlatHsK hl T) ∧ hsKNorm s (cumulantProdFlatHsK hl T) ≤ M_T ∧
      ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (β : Fin (krewLen T) → Fin J₀),
        hsKEval lam (cumulantProdFlatHsK hl T) (fun c => coarseCentroid hl hJ₀ (β c)) =
          cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T) := by
  have hblk : ∀ A ∈ cactusBlockSet T,
      IsHsK s (blockCumulantFlatHsK hl T A) ∧
      ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (β : Fin (krewLen T) → Fin J₀),
        hsKEval lam (blockCumulantFlatHsK hl T A) (fun c => coarseCentroid hl hJ₀ (β c)) =
          blockCumulantFlatCent hl hJ₀ A.card (outerBlockLabels A (β ∘ krewIdx T)) := by
    intro A _
    unfold blockCumulantFlatHsK blockCumulantFlatCent
    split_ifs with h2 h0
    · exact ⟨(hsK_const s _ 1).1, fun _ _ => hsKEval_const lam 1 _⟩
    · exact ⟨(hsK_const s _ 0).1, fun _ _ => by simp [hsKEval_const, nativeCumulantCentroid, h0]⟩
    · have hc := chebRep_to_hsK hl s (nativeQCumulant_chebRep hl A.card)
      have hp := hsK_pullback_bound hl hs (fun j : Fin A.card => krewIdx T (outerIdx A j)) hc.1
      refine ⟨hp.1, fun {J₀} hJ₀ β => ?_⟩
      rw [hsKEval_pullback hl hs _ hc.1 (fun c => coarseCentroid_mem hl hJ₀ (β c)),
        hc.2.2 _ (fun j => coarseCentroid_mem hl hJ₀ _)]
      simp [nativeCumulantCentroid, h0, outerBlockLabels]
  have hfold : ∀ L : List (Finset (Fin (k + 1))), (∀ A ∈ L, A ∈ cactusBlockSet T) →
      IsHsK s (L.foldr (fun A acc => hsKMul hl (blockCumulantFlatHsK hl T A) acc) (hsKConst 1)) ∧
      ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (β : Fin (krewLen T) → Fin J₀),
        hsKEval lam (L.foldr (fun A acc => hsKMul hl (blockCumulantFlatHsK hl T A) acc) (hsKConst 1))
          (fun c => coarseCentroid hl hJ₀ (β c)) =
        (L.map fun A => blockCumulantFlatCent hl hJ₀ A.card (outerBlockLabels A (β ∘ krewIdx T))).prod := by
    intro L; induction L with
    | nil =>
      intro _
      exact ⟨(hsK_const s _ 1).1, fun _ _ => by simp [hsKEval_const]⟩
    | cons A As ih =>
      intro hL
      have hA := hblk A (hL A List.mem_cons_self)
      have hAs := ih fun B hB => hL B (List.mem_cons_of_mem _ hB)
      have hm := hsK_mul hl hs hA.1 hAs.1
      refine ⟨hm.1, fun {J₀} hJ₀ β => ?_⟩
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rw [hsKEval_mul hl hs hA.1 hAs.1 (fun c => coarseCentroid_mem hl hJ₀ (β c)),
        hA.2 hJ₀ β, hAs.2 hJ₀ β]
  have hres := hfold (cactusBlockSet T).toList fun A hA => Finset.mem_toList.mp hA
  refine ⟨hsKNorm s (cumulantProdFlatHsK hl T) + 1, by linarith [hsKNorm_nonneg s (cumulantProdFlatHsK hl T)],
    hres.1, by linarith, fun {J₀} hJ₀ β => ?_⟩
  unfold cumulantProdFlatHsK cumulantProdFlatCent
  rw [hres.2 hJ₀ β]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Recursive `treeProd` array associated with any block-array family `f : ∀ r, (Fin r → Fin J₀) → ℂ`. -/
def flatCactusProd {J₀ : ℕ} (f : ∀ r, (Fin r → Fin J₀) → ℂ) :
    ∀ {k : ℕ}, RootedCactus k → (Fin k → Fin J₀) → ℂ
  | 0, .empty, _ => 1
  | _ + 1, .node V _ ch, αs => treeProd V (f V.card) (fun s => flatCactusProd f (ch s)) αs

/-- Recursive block product (without `normEqFactor`s) for any block-array family `f`. -/
def cactusBlockProd {J₀ : ℕ} (f : ∀ r, (Fin r → Fin J₀) → ℂ) :
    ∀ {k : ℕ}, RootedCactus k → (Fin k → Fin J₀) → ℂ
  | 0, .empty, _ => 1
  | _ + 1, .node V _ ch, αs =>
      f V.card (outerBlockLabels V αs) *
      ∏ s : Fin V.card, if 0 < gapLen V s then cactusBlockProd f (ch s) (gapSubword V αs s) else 1

/-- Number of `normEqFactor`s in `flatCactusProd`. -/
def flatEqCount : ∀ {k : ℕ}, RootedCactus k → ℕ
  | 0, .empty => 0
  | _ + 1, .node V _ ch =>
      ∑ s : Fin V.card, if 0 < gapLen V s then 1 + flatEqCount (ch s) else 0

theorem cactusBlockProd_eq_prod_blockSet {J₀ : ℕ} (f : ∀ r, (Fin r → Fin J₀) → ℂ)
    {k : ℕ} (T : RootedCactus (k + 1)) (αs : Fin (k + 1) → Fin J₀) :
    cactusBlockProd f T αs = ∏ A ∈ cactusBlockSet T, f A.card (outerBlockLabels A αs) := by
  -- Use the exact same induction as `cumulantProdFlat_eq_prod_blockSet`:
  have hgen : ∀ {n : ℕ} (T : RootedCactus n) (αs : Fin n → Fin J₀),
      cactusBlockProd f T αs = ∏ A ∈ cactusBlockSet T, f A.card (outerBlockLabels A αs) := by
    intro n T
    induction T with
    | empty => intro _; simp [cactusBlockProd, cactusBlockSet]
    | node V h0 ch ih =>
      intro αs
      simp only [cactusBlockProd]
      have hset : cactusBlockSet (.node V h0 ch) =
          insert V (Finset.univ.biUnion fun s : Fin V.card =>
            if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := rfl
      have hge_bounds : ∀ (s : Fin V.card) (j : Fin (gapLen V s)),
          (outerIdx V s).val < (gapEmbed V s j).val ∧
          (∀ hs : s.val + 1 < V.card, (gapEmbed V s j).val < (outerIdx V ⟨s.val + 1, hs⟩).val) := fun s j => by
        unfold gapEmbed; dsimp only
        refine ⟨by omega, fun hs => ?_⟩
        have hgl : gapLen V s = (outerIdx V ⟨s.val + 1, hs⟩).val - (outerIdx V s).val - 1 := by
          unfold gapLen gapEnd gapStart; rw [dif_pos hs]
        have hj := j.isLt; omega
      have hge_notV : ∀ (s : Fin V.card) (j : Fin (gapLen V s)), gapEmbed V s j ∉ V := fun s j hm => by
        obtain ⟨t, ht⟩ : ∃ t : Fin V.card, outerIdx V t = gapEmbed V s j := by
          have hmem : gapEmbed V s j ∈ V.sort (· ≤ ·) := (Finset.mem_sort _).mpr hm
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
          refine ⟨idx.cast (Finset.length_sort _), ?_⟩
          unfold outerIdx; simpa using hidx
        have hlt1 : (outerIdx V s).val < (outerIdx V t).val := ht ▸ (hge_bounds s j).1
        have hst : s < t := by
          by_contra hle; push_neg at hle
          have hmono := outerIdx_strictMono V
          rcases eq_or_lt_of_le hle with rfl | hts
          · exact lt_irrefl _ hlt1
          · exact lt_asymm hlt1 (hmono hts)
        have hs1 : s.val + 1 < V.card := lt_of_le_of_lt hst t.isLt
        have hle_next : (outerIdx V ⟨s.val + 1, hs1⟩).val ≤ (outerIdx V t).val := by
          rcases eq_or_lt_of_le (show (⟨s.val + 1, hs1⟩ : Fin V.card) ≤ t from hst) with hEq | hLt
          · rw [hEq]
          · exact (outerIdx_strictMono V hLt).le
        exact not_lt_of_ge hle_next (ht ▸ (hge_bounds s j).2 hs1)
      have hge_disj : ∀ {s₁ s₂ : Fin V.card}, s₁ ≠ s₂ → ∀ j₁ j₂, gapEmbed V s₁ j₁ ≠ gapEmbed V s₂ j₂ := by
        intro s₁ s₂ hne j₁ j₂ heq
        wlog hlt : s₁ < s₂ generalizing s₁ s₂ j₁ j₂
        · exact this (Ne.symm hne) j₂ j₁ heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
        have hs1 : s₁.val + 1 < V.card := lt_of_le_of_lt hlt s₂.isLt
        have h1 : (gapEmbed V s₁ j₁).val < (outerIdx V ⟨s₁.val + 1, hs1⟩).val := (hge_bounds s₁ j₁).2 hs1
        have h2 : (outerIdx V ⟨s₁.val + 1, hs1⟩).val ≤ (outerIdx V s₂).val := by
          rcases eq_or_lt_of_le (show (⟨s₁.val + 1, hs1⟩ : Fin V.card) ≤ s₂ from hlt) with hEq | hLt
          · rw [hEq]
          · exact (outerIdx_strictMono V hLt).le
        have h3 : (outerIdx V s₂).val < (gapEmbed V s₂ j₂).val := (hge_bounds s₂ j₂).1
        rw [heq] at h1; omega
      have hnotmem : V ∉ Finset.univ.biUnion (fun s : Fin V.card =>
          if 0 < gapLen V s then (cactusBlockSet (ch s)).image (Finset.image (gapEmbed V s)) else ∅) := by
        intro hm; rw [Finset.mem_biUnion] at hm; obtain ⟨s, _, hms⟩ := hm
        split_ifs at hms with hpos
        · rw [Finset.mem_image] at hms; obtain ⟨A, _, hA⟩ := hms
          have h0m : (⟨0, Nat.succ_pos _⟩ : Fin _) ∈ A.image (gapEmbed V s) := by rwa [hA]
          rw [Finset.mem_image] at h0m; obtain ⟨j, _, hj⟩ := h0m
          exact hge_notV s j (hj.symm ▸ h0)
        · exact Finset.notMem_empty _ hms
      rw [hset, Finset.prod_insert hnotmem, Finset.prod_biUnion]
      · congr 1; refine Finset.prod_congr rfl fun s _ => ?_
        split_ifs with hpos
        · rw [ih s (gapSubword V αs s),
            Finset.prod_image (fun A₁ _ A₂ _ h => Finset.image_injective (gapEmbed_injective V s) h)]
          refine Finset.prod_congr rfl fun A _ => ?_
          have hmono : StrictMono (gapEmbed V s) := fun a b hab => by
            show (gapEmbed V s a).val < (gapEmbed V s b).val
            unfold gapEmbed; dsimp only; omega
          have hcard : (A.image (gapEmbed V s)).card = A.card := Finset.card_image_of_injective A hmono.injective
          have hord : ∀ i : Fin A.card,
              outerIdx (A.image (gapEmbed V s)) (i.cast hcard.symm) = gapEmbed V s (outerIdx A i) := by
            intro i
            have hemb : ⇑((A.image (gapEmbed V s)).orderEmbOfFin hcard) = fun j => gapEmbed V s (outerIdx A j) :=
              (Finset.orderEmbOfFin_unique hcard
                (fun j => Finset.mem_image_of_mem _ (outerIdx_mem A j))
                (hmono.comp (outerIdx_strictMono A))).symm
            rw [outerIdx_eq_orderEmbOfFin, orderEmbOfFin_cast (A.image (gapEmbed V s)) rfl hcard hcard (i.cast hcard.symm),
              hemb]; simp
          have hgen_f : ∀ {p q : ℕ} (hpq : p = q) (u : Fin p → Fin J₀) (v : Fin q → Fin J₀),
              (∀ j : Fin p, u j = v (j.cast hpq)) → f p u = f q v := by
            intro p q hpq u v huv; subst hpq; congr 1; funext j; exact huv j
          exact hgen_f hcard.symm (outerBlockLabels A (gapSubword V αs s))
            (outerBlockLabels (A.image (gapEmbed V s)) αs) fun j => by
              simp only [outerBlockLabels, gapSubword, hord j, gapEmbed, gapStart]
        · simp
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro X hX₁ hX₂
        dsimp only at hX₁ hX₂
        split_ifs at hX₁ with hp1
        · split_ifs at hX₂ with hp2
          · rw [Finset.mem_image] at hX₁ hX₂
            obtain ⟨A₁, hA₁, rfl⟩ := hX₁; obtain ⟨A₂, _, hEq⟩ := hX₂
            have hne1 : A₁.Nonempty := by
              have haux : ∀ {m : ℕ} (T' : RootedCactus m) (A : Finset (Fin m)), A ∈ cactusBlockSet T' → A.Nonempty := by
                intro m T' A; cases T' with
                | empty => intro h; simp [cactusBlockSet] at h
                | node _ _ _ => intro h; exact (cactusToNCPFun _).nonempty A h
              exact haux (ch s₁) A₁ hA₁
            obtain ⟨j₁, hj₁⟩ := hne1
            have hm2 : gapEmbed V s₁ j₁ ∈ A₂.image (gapEmbed V s₂) := hEq ▸ Finset.mem_image_of_mem _ hj₁
            rw [Finset.mem_image] at hm2; obtain ⟨j₂, _, hj₂⟩ := hm2
            exact hge_disj hne j₁ j₂ hj₂.symm
          · exact Finset.notMem_empty _ hX₂
        · exact Finset.notMem_empty _ hX₁
  exact hgen T αs

theorem flatEqCount_add_krewerasLen : ∀ {k : ℕ} (T : RootedCactus k),
    flatEqCount T + (krewerasBlocks T).length = k
  | 0, .empty => by simp [flatEqCount, krewerasBlocks]
  | k + 1, .node V h0 ch => by
    have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hVpos Nat.one_pos⟩
    have hch_len : ∀ s : Fin V.card, 0 < gapLen V s →
        (krewerasBlocks (ch s)).length = (krewerasBlocksCore (ch s)).length + 1 := fun s hpos => by
      have haux : ∀ {m : ℕ} (T' : RootedCactus m), 0 < m →
          (krewerasBlocks T').length = (krewerasBlocksCore T').length + 1 := by
        intro m T' hm; cases T' with
        | empty => omega
        | node _ _ _ => simp [krewerasBlocks]
      exact haux (ch s) hpos
    have hcore_len : (krewerasBlocks (.node V h0 ch)).length =
        ∑ s : Fin V.card, (1 + if 0 < gapLen V s then (krewerasBlocksCore (ch s)).length else 0) := by
      simp only [krewerasBlocks, krewerasBlocksCore, List.length_append, List.length_singleton, List.length_flatMap]
      have hfm : (((List.finRange V.card).erase sLast).map (fun s : Fin V.card =>
            (if hs : s.val + 1 < V.card then
              if 0 < gapLen V s then
                ((krewerasBlocksCore (ch s)).map fun B => B.image (gapEmbed V s)) ++
                  [(rightSpineSet (ch s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs⟩}]
              else [{outerIdx V ⟨s.val + 1, hs⟩}]
            else []).length)).sum =
          ∑ s ∈ Finset.univ.erase sLast, (1 + if 0 < gapLen V s then (krewerasBlocksCore (ch s)).length else 0) := by
        let g : Fin V.card → ℕ := fun s => 1 + if 0 < gapLen V s then (krewerasBlocksCore (ch s)).length else 0
        have hmap_eq : ((List.finRange V.card).erase sLast).map (fun s : Fin V.card =>
              (if hs : s.val + 1 < V.card then
                if 0 < gapLen V s then
                  ((krewerasBlocksCore (ch s)).map fun B => B.image (gapEmbed V s)) ++
                    [(rightSpineSet (ch s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hs⟩}]
                else [{outerIdx V ⟨s.val + 1, hs⟩}]
              else []).length) =
            ((List.finRange V.card).erase sLast).map g := by
          refine List.map_congr_left fun s hs => ?_
          have hne : s ≠ sLast := ((List.Nodup.mem_erase_iff (List.nodup_finRange V.card)).mp hs).1
          have hlt : s.val + 1 < V.card := by
            have : s.val ≠ V.card - 1 := fun h => hne (Fin.ext h)
            have := s.isLt; omega
          rw [dif_pos hlt]; dsimp only [g]; split_ifs <;> simp [add_comm]
        rw [hmap_eq]
        have hperm : (List.finRange V.card).Perm (sLast :: (List.finRange V.card).erase sLast) :=
          List.perm_cons_erase (List.mem_finRange sLast)
        have hsum_all : ((List.finRange V.card).map g).sum = ∑ s : Fin V.card, g s := by
          rw [← Fin.sum_univ_def]
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin V.card)) g (Finset.mem_univ sLast)
        have hp_sum := (hperm.map g).sum_eq
        simp only [List.map_cons, List.sum_cons] at hp_sum
        rw [hsum_all, ← hsplit] at hp_sum
        exact Nat.add_left_cancel hp_sum.symm
      rw [hfm]
      have hlast : (if 0 < gapLen V sLast then ((krewerasBlocksCore (ch sLast)).map fun B => B.image (gapEmbed V sLast)).length else 0) + 1 =
          1 + if 0 < gapLen V sLast then (krewerasBlocksCore (ch sLast)).length else 0 := by
        split_ifs <;> simp [add_comm]
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin V.card))
        (fun s => 1 + if 0 < gapLen V s then (krewerasBlocksCore (ch s)).length else 0)
        (Finset.mem_univ sLast)
      dsimp only at hsplit
      have hlast_len : (if 0 < gapLen V sLast then List.map (fun B => Finset.image (gapEmbed V sLast) B) (krewerasBlocksCore (ch sLast)) else []).length =
          if 0 < gapLen V sLast then ((krewerasBlocksCore (ch sLast)).map fun B => B.image (gapEmbed V sLast)).length else 0 := by
        split_ifs <;> simp
      change (∑ s ∈ Finset.univ.erase sLast, (1 + if 0 < gapLen V s then (krewerasBlocksCore (ch s)).length else 0)) +
          (if 0 < gapLen V sLast then List.map (fun B => Finset.image (gapEmbed V sLast) B) (krewerasBlocksCore (ch sLast)) else []).length + 1 = _
      rw [hlast_len, add_assoc, hlast, add_comm]
      exact hsplit
    rw [hcore_len]; simp only [flatEqCount]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ s : Fin V.card,
        (if 0 < gapLen V s then 1 + flatEqCount (ch s) else 0) +
        (1 + if 0 < gapLen V s then (krewerasBlocksCore (ch s)).length else 0) =
        1 + gapLen V s := fun s => by
      by_cases hpos : 0 < gapLen V s
      · rw [if_pos hpos, if_pos hpos]
        have hih := flatEqCount_add_krewerasLen (ch s)
        have hcl := hch_len s hpos
        omega
      · rw [if_neg hpos, if_neg hpos]; omega
    rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact card_add_sum_gapLen V h0

/-- Recursive exact equivalence: `αs` is constant on every Kreweras block of `T` iff every non-empty gap
satisfies `αs (gapLeftIdx) = αs (gapRightIdx)` and `gapSubword` is constant on every Kreweras block of `ch s`. -/
theorem kreweras_const_node_iff {J₀ k : ℕ} (V : Finset (Fin (k + 1))) (h0 : ⟨0, Nat.succ_pos k⟩ ∈ V)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s)) (αs : Fin (k + 1) → Fin J₀) :
    (∀ B ∈ krewerasBlocks (.node V h0 ch), ∀ i ∈ B, ∀ j ∈ B, αs i = αs j) ↔
    (∀ s : Fin V.card, ∀ hpos : 0 < gapLen V s,
      αs (gapLeftIdx V s hpos) = αs (gapRightIdx (Nat.succ_pos k) V s) ∧
      ∀ B ∈ krewerasBlocks (ch s), ∀ i ∈ B, ∀ j ∈ B, gapSubword V αs s i = gapSubword V αs s j) := by
  have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hVpos Nat.one_pos⟩
  have h0_mem_rs : ∀ {m : ℕ} (hm : 0 < m) (T' : RootedCactus m), (⟨0, hm⟩ : Fin m) ∈ rightSpineSet T' := by
    intro m hm T'; cases T' with
    | empty => omega
    | node _ _ _ => exact zero_mem_rightSpineSet_loc _
  have hgl_eq : ∀ (s : Fin V.card) (hpos : 0 < gapLen V s),
      gapLeftIdx V s hpos = gapEmbed V s ⟨0, hpos⟩ := fun s hpos => by
    apply Fin.ext; simp [gapLeftIdx, gapEmbed, gapStart]
  have hgr_lt : ∀ (s : Fin V.card) (hs : s.val + 1 < V.card),
      gapRightIdx (Nat.succ_pos k) V s = outerIdx V ⟨s.val + 1, hs⟩ := fun s hs => by
    unfold gapRightIdx; rw [dif_pos hs]
  have hgr_last : gapRightIdx (Nat.succ_pos k) V sLast = ⟨0, Nat.succ_pos k⟩ := by
    unfold gapRightIdx; rw [dif_neg (by dsimp only [sLast]; omega)]
  have hch_krew : ∀ (s : Fin V.card) (hpos : 0 < gapLen V s),
      krewerasBlocks (ch s) = krewerasBlocksCore (ch s) ++ [rightSpineSet (ch s)] := fun s hpos => by
    have haux : ∀ {m : ℕ} (T' : RootedCactus m), 0 < m →
        krewerasBlocks T' = krewerasBlocksCore T' ++ [rightSpineSet T'] := by
      intro m T' hm; cases T' with
      | empty => omega
      | node _ _ _ => rfl
    exact haux (ch s) hpos
  constructor
  · intro hAll s hpos
    have hcore : ∀ B ∈ krewerasBlocksCore (ch s), ∀ i ∈ B, ∀ j ∈ B,
        gapSubword V αs s i = gapSubword V αs s j := fun B hB i hi j hj => by
      have hBmem : B.image (gapEmbed V s) ∈ krewerasBlocks (.node V h0 ch) := by
        simp only [krewerasBlocks, krewerasBlocksCore]
        rw [List.mem_append]; left; rw [List.mem_append]
        by_cases hsl : s = sLast
        · right; subst hsl; rw [if_pos hpos]; exact List.mem_map.mpr ⟨B, hB, rfl⟩
        · left; rw [List.mem_flatMap]
          refine ⟨s, (List.Nodup.mem_erase_iff (List.nodup_finRange V.card)).mpr ⟨hsl, List.mem_finRange s⟩, ?_⟩
          have hlt : s.val + 1 < V.card := by
            have : s.val ≠ V.card - 1 := fun h => hsl (Fin.ext h); have := s.isLt; omega
          rw [dif_pos hlt, if_pos hpos, List.mem_append]; left; exact List.mem_map.mpr ⟨B, hB, rfl⟩
      exact hAll _ hBmem _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj)
    have hrs_blk : ((rightSpineSet (ch s)).image (gapEmbed V s) ∪ {gapRightIdx (Nat.succ_pos k) V s}) ∈
        krewerasBlocks (.node V h0 ch) := by
      simp only [krewerasBlocks]
      by_cases hsl : s = sLast
      · subst hsl; rw [List.mem_append]; right; rw [List.mem_singleton]
        simp only [rightSpineSet]; rw [if_pos hpos, hgr_last]
        ext x; simp [sLast]
      · rw [List.mem_append]; left; simp only [krewerasBlocksCore]; rw [List.mem_append]; left; rw [List.mem_flatMap]
        refine ⟨s, (List.Nodup.mem_erase_iff (List.nodup_finRange V.card)).mpr ⟨hsl, List.mem_finRange s⟩, ?_⟩
        have hlt : s.val + 1 < V.card := by
          have : s.val ≠ V.card - 1 := fun h => hsl (Fin.ext h); have := s.isLt; omega
        rw [dif_pos hlt, if_pos hpos, hgr_lt s hlt, List.mem_append]; right; exact List.mem_singleton_self _
    refine ⟨?_, ?_⟩
    · rw [hgl_eq s hpos]
      exact hAll _ hrs_blk _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h0_mem_rs hpos (ch s))))
        _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · intro B hB i hi j hj
      rw [hch_krew s hpos, List.mem_append, List.mem_singleton] at hB
      rcases hB with hc | rfl
      · exact hcore B hc i hi j hj
      · exact hAll _ hrs_blk _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
          _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
  · intro hGaps B hB i hi j hj
    simp only [krewerasBlocks] at hB; rw [List.mem_append, List.mem_singleton] at hB
    rcases hB with hcore | rfl
    · simp only [krewerasBlocksCore] at hcore; rw [List.mem_append] at hcore
      rcases hcore with h1 | h2
      · rw [List.mem_flatMap] at h1; obtain ⟨s, hs_er, hBs⟩ := h1
        have hne : s ≠ sLast := ((List.Nodup.mem_erase_iff (List.nodup_finRange V.card)).mp hs_er).1
        have hlt : s.val + 1 < V.card := by
          have : s.val ≠ V.card - 1 := fun h => hne (Fin.ext h); have := s.isLt; omega
        rw [dif_pos hlt] at hBs
        by_cases hpos : 0 < gapLen V s
        · rw [if_pos hpos, List.mem_append, List.mem_singleton] at hBs
          rcases hBs with hmap | rfl
          · rw [List.mem_map] at hmap; obtain ⟨C, hC, rfl⟩ := hmap
            rw [Finset.mem_image] at hi hj
            obtain ⟨a, ha, rfl⟩ := hi; obtain ⟨b, hb, rfl⟩ := hj
            exact (hGaps s hpos).2 C (by rw [hch_krew s hpos, List.mem_append]; exact Or.inl hC) a ha b hb
          · have hgl := (hGaps s hpos).1
            rw [hgl_eq s hpos, hgr_lt s hlt] at hgl
            have hrs := (hGaps s hpos).2 (rightSpineSet (ch s))
              (by rw [hch_krew s hpos, List.mem_append]; exact Or.inr (List.mem_singleton_self _))
            have hmem : ∀ x ∈ (rightSpineSet (ch s)).image (gapEmbed V s) ∪ {outerIdx V ⟨s.val + 1, hlt⟩},
                αs x = αs (outerIdx V ⟨s.val + 1, hlt⟩) := fun x hx => by
              rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
              rcases hx with ⟨a, ha, rfl⟩ | rfl
              · exact (hrs a ha ⟨0, hpos⟩ (h0_mem_rs hpos (ch s))).trans hgl
              · rfl
            exact (hmem i hi).trans (hmem j hj).symm
        · rw [if_neg hpos, List.mem_singleton] at hBs; subst hBs
          rw [Finset.mem_singleton] at hi hj; rw [hi, hj]
      · by_cases hpos : 0 < gapLen V sLast
        · rw [if_pos hpos, List.mem_map] at h2; obtain ⟨C, hC, rfl⟩ := h2
          rw [Finset.mem_image] at hi hj
          obtain ⟨a, ha, rfl⟩ := hi; obtain ⟨b, hb, rfl⟩ := hj
          exact (hGaps sLast hpos).2 C (by rw [hch_krew sLast hpos, List.mem_append]; exact Or.inl hC) a ha b hb
        · rw [if_neg hpos] at h2; exact (List.not_mem_nil h2).elim
    · simp only [rightSpineSet] at hi hj
      by_cases hpos : 0 < gapLen V sLast
      · rw [if_pos hpos] at hi hj
        have hgl := (hGaps sLast hpos).1
        rw [hgl_eq sLast hpos, hgr_last] at hgl
        have hrs := (hGaps sLast hpos).2 (rightSpineSet (ch sLast))
          (by rw [hch_krew sLast hpos, List.mem_append]; exact Or.inr (List.mem_singleton_self _))
        have hmem : ∀ x ∈ insert (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ((rightSpineSet (ch sLast)).image (gapEmbed V sLast)),
            αs x = αs ⟨0, Nat.succ_pos k⟩ := fun x hx => by
          rw [Finset.mem_insert, Finset.mem_image] at hx
          rcases hx with rfl | ⟨a, ha, rfl⟩
          · rfl
          · exact (hrs a ha ⟨0, hpos⟩ (h0_mem_rs hpos (ch sLast))).trans hgl
        exact (hmem i hi).trans (hmem j hj).symm
      · rw [if_neg hpos, Finset.mem_singleton] at hi hj; rw [hi, hj]

theorem flatCactusProd_eq_mul_krewInd {J₀ : ℕ} (f : ∀ r, (Fin r → Fin J₀) → ℂ) :
    ∀ {k : ℕ} (T : RootedCactus k) (αs : Fin k → Fin J₀),
      flatCactusProd f T αs =
        (if ∀ B ∈ krewerasBlocks T, ∀ i ∈ B, ∀ j ∈ B, αs i = αs j then
          ((J₀ : ℂ) ^ (flatEqCount T)) * cactusBlockProd f T αs
        else 0)
  | 0, .empty, _ => by simp [flatCactusProd, flatEqCount, cactusBlockProd, krewerasBlocks]
  | k + 1, .node V h0 ch, αs => by
    simp only [flatCactusProd, treeProd, cactusBlockProd, flatEqCount]
    by_cases hAll : ∀ B ∈ krewerasBlocks (.node V h0 ch), ∀ i ∈ B, ∀ j ∈ B, αs i = αs j
    · rw [if_pos hAll]
      have hGaps := (kreweras_const_node_iff V h0 ch αs).mp hAll
      have hprod : (∏ s : Fin V.card,
            if hpos : 0 < gapLen V s then
              normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k) V s) *
                flatCactusProd f (ch s) (gapSubword V αs s)
            else 1) =
          ((J₀ : ℂ) ^ (∑ s : Fin V.card, if 0 < gapLen V s then 1 + flatEqCount (ch s) else 0)) *
            ∏ s : Fin V.card, if 0 < gapLen V s then cactusBlockProd f (ch s) (gapSubword V αs s) else 1 := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ => ?_
        by_cases hpos : 0 < gapLen V s
        · rw [dif_pos hpos, if_pos hpos, if_pos hpos,
            flatCactusProd_eq_mul_krewInd f (ch s) (gapSubword V αs s), if_pos (hGaps s hpos).2]
          unfold normEqFactor; rw [if_pos (hGaps s hpos).1, pow_add, pow_one]; ring
        · rw [dif_neg hpos, if_neg hpos, if_neg hpos, pow_zero, mul_one]
      rw [hprod]; ring
    · rw [if_neg hAll]
      have hnot := mt (kreweras_const_node_iff V h0 ch αs).mpr hAll
      push_neg at hnot; obtain ⟨s₀, hpos₀, hbad⟩ := hnot
      have hzero_s0 : (if hpos : 0 < gapLen V s₀ then
            normEqFactor J₀ αs (gapLeftIdx V s₀ hpos) (gapRightIdx (Nat.succ_pos k) V s₀) *
              flatCactusProd f (ch s₀) (gapSubword V αs s₀)
          else 1) = 0 := by
        rw [dif_pos hpos₀]
        by_cases heq : αs (gapLeftIdx V s₀ hpos₀) = αs (gapRightIdx (Nat.succ_pos k) V s₀)
        · have hnc : ¬ (∀ B ∈ krewerasBlocks (ch s₀), ∀ i ∈ B, ∀ j ∈ B, gapSubword V αs s₀ i = gapSubword V αs s₀ j) := by
            push_neg; exact hbad heq
          rw [flatCactusProd_eq_mul_krewInd f (ch s₀) (gapSubword V αs s₀), if_neg hnc, mul_zero]
        · unfold normEqFactor; rw [if_neg heq, zero_mul]
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) hzero_s0, mul_zero]

/-- Exact identity equating `sliceL1` of `flatCactusProd f T - flatCactusProd g T` with the
Kreweras-collapsed 1-pinned `L¹` average of `cactusBlockProd f T - cactusBlockProd g T`. -/
theorem sliceL1_flatCactusProd_sub_eq_krew {J₀ k : ℕ} (hJ₀ : 0 < J₀)
    (f g : ∀ r, (Fin r → Fin J₀) → ℂ) (T : RootedCactus (k + 1)) (α₀ : Fin J₀) :
    sliceL1 hJ₀ (fun αs => flatCactusProd f T αs - flatCactusProd g T αs) α₀ =
      ((J₀ : ℝ)⁻¹ ^ (krewLen T - 1)) *
        ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀),
          ‖cactusBlockProd f T (β ∘ krewIdx T) - cactusBlockProd g T (β ∘ krewIdx T)‖ := by
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hcnt : flatEqCount T + krewLen T = k + 1 := flatEqCount_add_krewerasLen T
  have hkpos : 1 ≤ krewLen T := krewLen_pos T
  unfold sliceL1
  -- Filter to Kreweras-constant tuples (all others contribute `0`):
  let Sα := Finset.univ.filter (fun αs : Fin (k + 1) → Fin J₀ => ∀ hk : 0 < k + 1, αs ⟨0, hk⟩ = α₀)
  let Sαc := Sα.filter (fun αs => ∀ B ∈ krewerasBlocks T, ∀ i ∈ B, ∀ j ∈ B, αs i = αs j)
  let Sβ := Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀)
  have hfilt : (∑ αs ∈ Sα, ‖flatCactusProd f T αs - flatCactusProd g T αs‖) =
      ∑ αs ∈ Sαc, ((J₀ : ℝ) ^ (flatEqCount T)) * ‖cactusBlockProd f T αs - cactusBlockProd g T αs‖ := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun αs => ∀ B ∈ krewerasBlocks T, ∀ i ∈ B, ∀ j ∈ B, αs i = αs j) Sα)]
    · refine Finset.sum_congr rfl fun αs hαs => ?_
      have hc := (Finset.mem_filter.mp hαs).2
      rw [flatCactusProd_eq_mul_krewInd f T αs, flatCactusProd_eq_mul_krewInd g T αs,
        if_pos hc, if_pos hc, ← mul_sub, norm_mul, norm_pow, Complex.norm_natCast]
    · intro αs _ hnot
      have hnc : ¬ (∀ B ∈ krewerasBlocks T, ∀ i ∈ B, ∀ j ∈ B, αs i = αs j) := fun hc =>
        hnot (Finset.mem_filter.mpr ⟨‹_›, hc⟩)
      rw [flatCactusProd_eq_mul_krewInd f T αs, flatCactusProd_eq_mul_krewInd g T αs,
        if_neg hnc, if_neg hnc]
      simp
  rw [hfilt, ← Finset.mul_sum]
  have hbij : (∑ αs ∈ Sαc, ‖cactusBlockProd f T αs - cactusBlockProd g T αs‖) =
      ∑ β ∈ Sβ, ‖cactusBlockProd f T (β ∘ krewIdx T) - cactusBlockProd g T (β ∘ krewIdx T)‖ := by
    refine Finset.sum_bij (fun αs _ => fun c => αs (krewRep T c)) ?_ ?_ ?_ ?_
    · intro αs hαs
      rw [Finset.mem_filter] at hαs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : αs 0 = α₀ := (Finset.mem_filter.mp hαs.1).2 (Nat.succ_pos k)
      have hsame : αs (krewRep T (krewIdx T 0)) = αs 0 :=
        hαs.2 _ (List.getElem_mem _) _ (krewRep_mem T (krewIdx T 0)) _ (mem_krewIdx T 0)
      exact hsame.trans h0
    · intro a ha b hb hab
      funext i
      have hca := (Finset.mem_filter.mp ha).2 _ (List.getElem_mem _) i (mem_krewIdx T i) (krewRep T (krewIdx T i)) (krewRep_mem T (krewIdx T i))
      have hcb := (Finset.mem_filter.mp hb).2 _ (List.getElem_mem _) i (mem_krewIdx T i) (krewRep T (krewIdx T i)) (krewRep_mem T (krewIdx T i))
      rw [hca, hcb]; exact congrFun hab (krewIdx T i)
    · intro β hβ
      refine ⟨β ∘ krewIdx T, ?_, funext fun c => by simp [krewIdx_krewRep]⟩
      rw [Finset.mem_filter] at hβ ⊢
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => hβ.2⟩, fun B hB i hi j hj => ?_⟩
      simp only [Function.comp_apply]
      have hsame : krewIdx T i = krewIdx T j := (krewIdx_eq_iff T i j).mpr ⟨B, hB, hi, hj⟩
      rw [hsame]
    · intro αs hαs
      have heq : αs = (fun c => αs (krewRep T c)) ∘ krewIdx T := funext fun i =>
        (Finset.mem_filter.mp hαs).2 _ (List.getElem_mem _) i (mem_krewIdx T i) (krewRep T (krewIdx T i)) (krewRep_mem T (krewIdx T i))
      conv_lhs => rw [heq]
  rw [hbij, ← mul_assoc]
  congr 1
  have hexp : k = flatEqCount T + (krewLen T - 1) := by omega
  simp only [Nat.add_sub_cancel]
  have hpow_cancel : (J₀ : ℝ)⁻¹ ^ k * (J₀ : ℝ) ^ flatEqCount T = (J₀ : ℝ)⁻¹ ^ (krewLen T - 1) := by
    have hk_pow : (J₀ : ℝ)⁻¹ ^ k = (J₀ : ℝ)⁻¹ ^ (flatEqCount T + (krewLen T - 1)) := congrArg ((J₀ : ℝ)⁻¹ ^ ·) hexp
    rw [hk_pow, pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hJ₀p.ne', one_pow, one_mul]
  exact hpow_cancel

/-- Recursive `supSliceL1` bound for `flatCactusProd f T` in terms of `supSliceL1 (f r)`. -/
theorem supSliceL1_flatCactusProd_le {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (f : ∀ r, (Fin r → Fin J₀) → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ r, 1 ≤ r → r ≤ 12 → supSliceL1 hJ₀ (f r) ≤ M) :
    ∀ {k : ℕ} (hk : k ≤ 12) (T : RootedCactus k),
      supSliceL1 hJ₀ (flatCactusProd f T) ≤ M ^ k
  | 0, _, .empty => by
    rw [pow_zero]
    rw [supSliceL1_le_iff]; intro α₀; simp [sliceL1, flatCactusProd]
  | k + 1, hk, .node V h0 ch => by
    change supSliceL1 hJ₀ (treeProd V (f V.card) (fun s => flatCactusProd f (ch s))) ≤ _
    have hV1 : 1 ≤ V.card := Finset.card_pos.mpr ⟨_, h0⟩
    have hVle : V.card ≤ k + 1 := (Finset.card_le_univ V).trans_eq (Fintype.card_fin (k + 1))
    have htree := supSliceL1_treeProd_le hJ₀ V h0 (f V.card) (fun s => flatCactusProd f (ch s))
    have hch : ∀ s : Fin V.card, (if 0 < gapLen V s then supSliceL1 hJ₀ (flatCactusProd f (ch s)) else 1) ≤
        M ^ (gapLen V s) := fun s => by
      split_ifs with hpos
      · have hgle : gapLen V s ≤ k + 1 := by
          have := card_add_sum_gapLen V h0
          have hs_le := Finset.single_le_sum (f := fun t : Fin V.card => gapLen V t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
          dsimp only at hs_le
          omega
        exact supSliceL1_flatCactusProd_le hJ₀ f hM hf (hgle.trans hk) (ch s)
      · have hg0 : gapLen V s = 0 := by omega
        rw [hg0, pow_zero]
    have hprod_le : (∏ s : Fin V.card, if 0 < gapLen V s then supSliceL1 hJ₀ (flatCactusProd f (ch s)) else 1) ≤
        M ^ (∑ s : Fin V.card, gapLen V s) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun s _ => by split_ifs; exact supSliceL1_nonneg hJ₀ _; exact zero_le_one) fun s _ => hch s
    have hM1 : M ≤ M ^ V.card := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ V.card := pow_le_pow_right₀ hM hV1
    refine htree.trans ?_
    calc supSliceL1 hJ₀ (f V.card) * ∏ s, _
        ≤ M ^ V.card * M ^ (∑ s : Fin V.card, gapLen V s) :=
          mul_le_mul ((hf V.card hV1 (hVle.trans hk)).trans hM1) hprod_le
            (Finset.prod_nonneg fun s _ => by split_ifs; exact supSliceL1_nonneg hJ₀ _; exact zero_le_one) (by positivity)
      _ = M ^ (V.card + ∑ s : Fin V.card, gapLen V s) := (pow_add M _ _).symm
      _ = M ^ (k + 1) := by rw [card_add_sum_gapLen V h0]

/-- Recursive `supSliceL1` difference bound for `flatCactusProd f T - flatCactusProd g T` (`k ≤ 12`). -/
theorem supSliceL1_flatCactusProd_sub_le {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (f g : ∀ r, (Fin r → Fin J₀) → ℂ) {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hf : ∀ r, 1 ≤ r → r ≤ 12 → supSliceL1 hJ₀ (f r) ≤ M)
    (hg : ∀ r, 1 ≤ r → r ≤ 12 → supSliceL1 hJ₀ (g r) ≤ M)
    (hfg : ∀ r, 1 ≤ r → r ≤ 12 → supSliceL1 hJ₀ (fun αs => f r αs - g r αs) ≤ δ) :
    ∀ {k : ℕ} (hk : k ≤ 12) (T : RootedCactus k),
      supSliceL1 hJ₀ (fun αs => flatCactusProd f T αs - flatCactusProd g T αs) ≤
        (k : ℝ) * M ^ k * δ
  | 0, _, .empty => by
    have h0 : (fun αs => flatCactusProd f .empty αs - flatCactusProd g .empty αs) = fun _ => 0 := by
      funext _; simp [flatCactusProd]
    rw [h0, supSliceL1_le_iff]; intro α₀; simp [sliceL1]
  | k + 1, hk, .node V h0 ch => by
    change supSliceL1 hJ₀ (fun αs => treeProd V (f V.card) (fun s => flatCactusProd f (ch s)) αs -
      treeProd V (g V.card) (fun s => flatCactusProd g (ch s)) αs) ≤ _
    have hV1 : 1 ≤ V.card := Finset.card_pos.mpr ⟨_, h0⟩
    have hVle : V.card ≤ k + 1 := (Finset.card_le_univ V).trans_eq (Fintype.card_fin (k + 1))
    have hgle : ∀ s : Fin V.card, gapLen V s ≤ k := fun s => by
      have := card_add_sum_gapLen V h0
      have hs_le := Finset.single_le_sum (f := fun t : Fin V.card => gapLen V t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      dsimp only at hs_le
      omega
    have hsub := supSliceL1_treeProd_sub_le hJ₀ V h0 (f V.card) (g V.card)
      (fun s => flatCactusProd f (ch s)) (fun s => flatCactusProd g (ch s))
      M (hg V.card hV1 (hVle.trans hk))
      (fun s => M ^ (gapLen V s))
      (fun s _ => supSliceL1_flatCactusProd_le hJ₀ f hM hf ((hgle s).trans (by omega)) (ch s))
      (fun s _ => supSliceL1_flatCactusProd_le hJ₀ g hM hg ((hgle s).trans (by omega)) (ch s))
      (fun s => by positivity)
    dsimp only at hsub
    have hprod_all : (∏ s : Fin V.card, if 0 < gapLen V s then M ^ gapLen V s else 1) =
        M ^ (∑ s : Fin V.card, gapLen V s) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs with hp
      · rfl
      · have hg0 : gapLen V s = 0 := by omega
        rw [hg0, pow_zero]
    have hprod_le_Mk : M ^ (∑ s : Fin V.card, gapLen V s) ≤ M ^ (k + 1) := by
      have := card_add_sum_gapLen V h0
      exact pow_le_pow_right₀ hM (by omega)
    have hterm1 : supSliceL1 hJ₀ (fun β => f V.card β - g V.card β) *
          (∏ s : Fin V.card, if 0 < gapLen V s then M ^ gapLen V s else 1) ≤
        M ^ (k + 1) * δ := by
      rw [hprod_all, mul_comm]
      exact mul_le_mul hprod_le_Mk (hfg V.card hV1 (hVle.trans hk)) (supSliceL1_nonneg hJ₀ _) (by positivity)
    have hterm2 : M * ∑ t : Fin V.card,
          (if 0 < gapLen V t then
            supSliceL1 hJ₀ (fun γ => flatCactusProd f (ch t) γ - flatCactusProd g (ch t) γ) *
              ∏ s ∈ Finset.univ.erase t, (if 0 < gapLen V s then M ^ gapLen V s else 1)
          else 0) ≤
        ((∑ t : Fin V.card, gapLen V t : ℕ) : ℝ) * M ^ (k + 1) * δ := by
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs with hpos
      · have hih := supSliceL1_flatCactusProd_sub_le hJ₀ f g hM hδ hf hg hfg ((hgle t).trans (by omega)) (ch t)
        have hpe : (∏ s ∈ Finset.univ.erase t, if 0 < gapLen V s then M ^ gapLen V s else 1) =
            M ^ (∑ s ∈ Finset.univ.erase t, gapLen V s) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun s _ => ?_
          split_ifs with hp; · rfl
          · have hg0 : gapLen V s = 0 := by omega
            rw [hg0, pow_zero]
        rw [hpe]
        have hexp : 1 + gapLen V t + ∑ s ∈ Finset.univ.erase t, gapLen V s ≤ k + 1 := by
          have hs1 := Finset.add_sum_erase Finset.univ (fun s : Fin V.card => gapLen V s) (Finset.mem_univ t)
          dsimp only at hs1
          have := card_add_sum_gapLen V h0
          omega
        calc M * (supSliceL1 hJ₀ _ * M ^ (∑ s ∈ Finset.univ.erase t, gapLen V s))
            ≤ M * (((gapLen V t : ℝ) * M ^ gapLen V t * δ) * M ^ (∑ s ∈ Finset.univ.erase t, gapLen V s)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hih (by positivity)) (by positivity)
          _ = (gapLen V t : ℝ) * (M ^ (1 + gapLen V t + ∑ s ∈ Finset.univ.erase t, gapLen V s)) * δ := by
              rw [pow_add, pow_add, pow_one]; ring
          _ ≤ (gapLen V t : ℝ) * M ^ (k + 1) * δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hexp) (Nat.cast_nonneg _)) hδ
      · have hg0 : gapLen V t = 0 := by omega
        simp [hg0]
    have hsum_le : (1 : ℝ) + ((∑ t : Fin V.card, gapLen V t : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have := card_add_sum_gapLen V h0
      exact_mod_cast (show 1 + ∑ t : Fin V.card, gapLen V t ≤ k + 1 by omega)
    refine hsub.trans ?_
    refine (add_le_add hterm1 hterm2).trans ?_
    have hcomb : M ^ (k + 1) * δ + ((∑ t : Fin V.card, gapLen V t : ℕ) : ℝ) * M ^ (k + 1) * δ =
        (1 + ((∑ t : Fin V.card, gapLen V t : ℕ) : ℝ)) * M ^ (k + 1) * δ := by ring
    rw [hcomb]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le (by positivity)) hδ

/-- Degree-indexed flat-`κ₂` cumulant array: `1` for `r = 2`, else `normCumulantArray J₀ m r`. -/
def blockCumulantFlatFun (J₀ : ℕ) (m : List (Fin J₀) → ℂ) (r : ℕ) (αs : Fin r → Fin J₀) : ℂ :=
  if r = 2 then 1 else normCumulantArray J₀ m r αs

/-- Uniform `1 ≤ r ≤ 12` `supSliceL1` bound for `blockCumulantFlatFun J₀ m r - blockCumulantFlatCent hl hJ₀ r`:
at `r = 1`, both vanish; at `r = 2`, both equal `1`; for `3 ≤ r ≤ 12`,
`supSliceL1 ≤ J₀⁻¹ * coarseArrayDiscrepancy + C_nat * d₀²` (in fact `J₀⁻² * ε_arr + C_nat * d₀²`)! -/
theorem blockCumulantFlat_sub_cent_supSliceL1_le {lam : ℝ} (hl : 0 < lam) :
    ∃ M_b C_b : ℝ, 1 ≤ M_b ∧ 0 < C_b ∧
      ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
        (_hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
        (hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
        (r : ℕ), 1 ≤ r → r ≤ 12 →
        supSliceL1 hJ₀ (blockCumulantFlatFun J₀ m r) ≤ M_b ∧
        supSliceL1 hJ₀ (blockCumulantFlatCent hl hJ₀ r) ≤ M_b ∧
        supSliceL1 hJ₀ (fun αs => blockCumulantFlatFun J₀ m r αs - blockCumulantFlatCent hl hJ₀ r αs) ≤
          (J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            C_b * (coarseMeshDiam hl hJ₀) ^ 2 := by
  -- Collect per-degree bounds for `r ∈ Finset.Icc 1 12`:
  have hper_avg : ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 ≤ C ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀),
      supSliceL1 hJ₀ (fun αs => normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs -
        nativeCumulantCellAvg hl hJ₀ r αs) ≤ C * (coarseMeshDiam hl hJ₀) ^ 2 := fun r hr =>
    normCumulantArray_sub_nativeCumulantCellAvg_supSliceL1_le hl hr
  choose C_sl hC_sl_nn hC_sl using hper_avg
  obtain ⟨C_cent, hC_cent_nn, hC_cent⟩ := nativeCumulantCellAvg_sub_centroid_le hl
  -- Uniform pointwise bound on `nativeCumulantCentroid hl hJ₀ r` for `1 ≤ r ≤ 12`:
  have hcent_pt : ∀ r : ℕ, 1 ≤ r → ∃ M : ℝ, 0 ≤ M ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (αs : Fin r → Fin J₀),
      ‖nativeCumulantCentroid hl hJ₀ r αs‖ ≤ M := fun r hr => by
    have hc := chebRep_to_hsK hl 3 (nativeQCumulant_chebRep hl r)
    refine ⟨(Real.sqrt 2 * qHermiteConst lam) ^ r * hsKNorm 3 (chebRepToHsK hl (nativeQCumulant_chebRep hl r)),
      mul_nonneg (pow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (qHermiteConst_pos hl).le) r) (hsKNorm_nonneg 3 _),
      fun {J₀} hJ₀ αs => ?_⟩
    unfold nativeCumulantCentroid; rw [if_neg (by omega)]
    rw [← hc.2.2 (fun j => coarseCentroid hl hJ₀ (αs j)) (fun j => coarseCentroid_mem hl hJ₀ (αs j))]
    exact (hsK_eval_le hl (by omega) hc.1 (fun j => coarseCentroid_mem hl hJ₀ (αs j))).2
  choose M_pt hM_pt_nn hM_pt using hcent_pt
  let C_sl_sum : ℝ := ∑ r ∈ Finset.range 13, if hr : 1 ≤ r then C_sl r hr else 0
  let M_pt_sum : ℝ := ∑ r ∈ Finset.range 13, if hr : 1 ≤ r then M_pt r hr else 0
  have hC_sl_sum_nn : 0 ≤ C_sl_sum := Finset.sum_nonneg fun r _ => by split_ifs with hr; exact hC_sl_nn r hr; exact le_rfl
  have hM_pt_sum_nn : 0 ≤ M_pt_sum := Finset.sum_nonneg fun r _ => by split_ifs with hr; exact hM_pt_nn r hr; exact le_rfl
  let C_b : ℝ := C_sl_sum + C_cent + 1
  have hCb_pos : 0 < C_b := by dsimp only [C_b]; linarith
  have hqw_nn : 0 ≤ quantileWidthConst hl := by
    have h0 := coarseMeshDiam_nonneg hl Nat.zero_lt_one
    have h1 := coarseMeshDiam_le hl Nat.zero_lt_one
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact h0.trans h1
  let M_b : ℝ := 1 + M_pt_sum + 1 + C_b * (quantileWidthConst hl) ^ 2
  have hMb_pos : 1 ≤ M_b := by dsimp only [M_b]; nlinarith [hCb_pos, sq_nonneg (quantileWidthConst hl)]
  refine ⟨M_b, C_b, hMb_pos, hCb_pos, fun {J₀} hJ₀ m hm1 hdisc_le1 r hr1 hr12 => ?_⟩
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hJ₀_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
  have hd0_le : coarseMeshDiam hl hJ₀ ≤ quantileWidthConst hl := by
    have h1 := coarseMeshDiam_le hl hJ₀
    have hpow : (J₀ : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ₀_ge1 (by norm_num)
    exact h1.trans (mul_le_of_le_one_right hqw_nn hpow)
  -- First prove `supSliceL1 (blockCumulantFlatCent r) ≤ 1 + M_pt_sum`:
  have hcent_bd : supSliceL1 hJ₀ (blockCumulantFlatCent hl hJ₀ r) ≤ 1 + M_pt_sum := by
    refine supSliceL1_le_of_pointwise hJ₀ _ (by positivity) fun αs => ?_
    unfold blockCumulantFlatCent
    split_ifs with h2
    · simp; linarith
    · refine (hM_pt r hr1 hJ₀ αs).trans ?_
      have hle : M_pt r hr1 ≤ M_pt_sum := by
        have hmem : r ∈ Finset.range 13 := Finset.mem_range.mpr (by omega)
        have hs := Finset.single_le_sum (f := fun q => if hq : 1 ≤ q then M_pt q hq else 0)
          (fun q _ => by dsimp only; split_ifs with hq; exact hM_pt_nn q hq; exact le_rfl) hmem
        simpa [hr1] using hs
      linarith
  -- Now prove the difference bound:
  have hdiff_bd : supSliceL1 hJ₀ (fun αs => blockCumulantFlatFun J₀ m r αs - blockCumulantFlatCent hl hJ₀ r αs) ≤
      (J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + C_b * (coarseMeshDiam hl hJ₀) ^ 2 := by
    by_cases hr2 : r = 2
    · subst hr2
      have h0 : (fun αs => blockCumulantFlatFun J₀ m 2 αs - blockCumulantFlatCent hl hJ₀ 2 αs) = fun _ => 0 := by
        funext _; simp [blockCumulantFlatFun, blockCumulantFlatCent]
      rw [h0, supSliceL1_le_iff]; intro α₀
      simp only [sliceL1, norm_zero, Finset.sum_const_zero, mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) (coarseArrayDiscrepancy_nonneg _ _ _)) (by positivity)
    · by_cases hr1' : r = 1
      · subst hr1'
        have h0 : (fun αs => blockCumulantFlatFun J₀ m 1 αs - blockCumulantFlatCent hl hJ₀ 1 αs) = fun _ => 0 := by
          funext αs; simp [blockCumulantFlatFun, blockCumulantFlatCent, hm1 αs,
            nativeCumulantCentroid_odd_eq_zero hl hJ₀ odd_one αs]
        rw [h0, supSliceL1_le_iff]; intro α₀
        simp only [sliceL1, norm_zero, Finset.sum_const_zero, mul_zero]
        exact add_nonneg (mul_nonneg (by positivity) (coarseArrayDiscrepancy_nonneg _ _ _)) (by positivity)
      · have hr3 : 3 ≤ r := by omega
        have hrew : (fun αs => blockCumulantFlatFun J₀ m r αs - blockCumulantFlatCent hl hJ₀ r αs) =
            fun αs => (normCumulantArray J₀ m r αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs) +
              ((normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs - nativeCumulantCellAvg hl hJ₀ r αs) +
               (nativeCumulantCellAvg hl hJ₀ r αs - nativeCumulantCentroid hl hJ₀ r αs)) := by
          funext αs; simp only [blockCumulantFlatFun, blockCumulantFlatCent, hr2, ↓reduceIte]; ring
        rw [hrew]
        -- Piece 1: `supSliceL1 (κ_m - κ_nat) ≤ (J₀⁻¹)^{r-1} * projEntryNorm ≤ J₀⁻¹ * coarseArrayDiscrepancy`:
        have hp1 : supSliceL1 hJ₀ (fun αs => normCumulantArray J₀ m r αs -
              normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs) ≤
            (J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) := by
          rw [supSliceL1_le_iff]; intro α₀; unfold sliceL1
          have hsum_le : (∑ αs ∈ Finset.univ.filter (fun αs : Fin r → Fin J₀ => ∀ hk : 0 < r, αs ⟨0, hk⟩ = α₀),
                ‖normCumulantArray J₀ m r αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs‖) ≤
              projEntryNorm (fun αs => normCumulantArray J₀ m r αs -
                normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _).trans_eq rfl
          have hproj_le : projEntryNorm (fun αs => normCumulantArray J₀ m r αs -
                normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs) ≤
              coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) := by
            have hrm : r ∈ Finset.Icc 1 coarseCensusMaxDeg := by rw [Finset.mem_Icc]; unfold coarseCensusMaxDeg; omega
            unfold coarseArrayDiscrepancy
            have hs := Finset.single_le_sum (f := fun k =>
                projEntryNorm (fun αs : Fin k → Fin J₀ => normMomentArray J₀ m k αs - normMomentArray J₀ (nativeCoarseMoment hl hJ₀) k αs) +
                projEntryNorm (fun αs : Fin k → Fin J₀ => normCumulantArray J₀ m k αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k αs) +
                ((allRootedCacti k).map fun T => projEntryNorm (fun αs : Fin k → Fin J₀ => cactusArrayVal J₀ m T αs - cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs)).sum)
              (fun k _ => add_nonneg (add_nonneg (projEntryNorm_nonneg _) (projEntryNorm_nonneg _))
                (List.sum_nonneg fun x hx => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx; exact projEntryNorm_nonneg _)) hrm
            have ha1 := projEntryNorm_nonneg (fun αs : Fin r → Fin J₀ => normMomentArray J₀ m r αs - normMomentArray J₀ (nativeCoarseMoment hl hJ₀) r αs)
            have ha3 : 0 ≤ ((allRootedCacti r).map fun T => projEntryNorm (fun αs : Fin r → Fin J₀ => cactusArrayVal J₀ m T αs - cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs)).sum :=
              List.sum_nonneg fun x hx => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx; exact projEntryNorm_nonneg _
            linarith
          have hpow_le : (J₀ : ℝ)⁻¹ ^ (r - 1) ≤ (J₀ : ℝ)⁻¹ := by
            have hinv_le1 : (J₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ₀_ge1
            calc (J₀ : ℝ)⁻¹ ^ (r - 1) ≤ (J₀ : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) hinv_le1 (by omega)
              _ = (J₀ : ℝ)⁻¹ := pow_one _
          exact mul_le_mul hpow_le (hsum_le.trans hproj_le) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
        -- Piece 2: `supSliceL1 (κ_nat - κ_avg) ≤ C_sl_sum * d₀²`
        have hp2 : supSliceL1 hJ₀ (fun αs => normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs -
              nativeCumulantCellAvg hl hJ₀ r αs) ≤ C_sl_sum * (coarseMeshDiam hl hJ₀) ^ 2 := by
          refine (hC_sl r hr1 hJ₀).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          have hmem : r ∈ Finset.range 13 := Finset.mem_range.mpr (by omega)
          have hs := Finset.single_le_sum (f := fun q => if hq : 1 ≤ q then C_sl q hq else 0)
            (fun q _ => by dsimp only; split_ifs with hq; exact hC_sl_nn q hq; exact le_rfl) hmem
          simpa [hr1] using hs
        -- Piece 3: `supSliceL1 (κ_avg - κ_cent) ≤ C_cent * d₀²`
        have hp3 : supSliceL1 hJ₀ (fun αs => nativeCumulantCellAvg hl hJ₀ r αs -
              nativeCumulantCentroid hl hJ₀ r αs) ≤ C_cent * (coarseMeshDiam hl hJ₀) ^ 2 :=
          supSliceL1_le_of_pointwise hJ₀ _ (mul_nonneg hC_cent_nn (sq_nonneg _)) fun αs =>
            hC_cent r hr1 hr12 hJ₀ αs
        have hadd1 := supSliceL1_add_le hJ₀
          (fun αs : Fin r → Fin J₀ => normCumulantArray J₀ m r αs - normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs)
          (fun αs : Fin r → Fin J₀ => (normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs - nativeCumulantCellAvg hl hJ₀ r αs) +
            (nativeCumulantCellAvg hl hJ₀ r αs - nativeCumulantCentroid hl hJ₀ r αs))
        have hadd2 := supSliceL1_add_le hJ₀
          (fun αs : Fin r → Fin J₀ => normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) r αs - nativeCumulantCellAvg hl hJ₀ r αs)
          (fun αs : Fin r → Fin J₀ => nativeCumulantCellAvg hl hJ₀ r αs - nativeCumulantCentroid hl hJ₀ r αs)
        have hcb : C_sl_sum * (coarseMeshDiam hl hJ₀) ^ 2 + C_cent * (coarseMeshDiam hl hJ₀) ^ 2 ≤
            C_b * (coarseMeshDiam hl hJ₀) ^ 2 := by
          have hle : C_sl_sum + C_cent ≤ C_b := by dsimp only [C_b]; linarith
          exact (show C_sl_sum * (coarseMeshDiam hl hJ₀) ^ 2 + C_cent * (coarseMeshDiam hl hJ₀) ^ 2 =
            (C_sl_sum + C_cent) * (coarseMeshDiam hl hJ₀) ^ 2 by ring).trans_le
            (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
        linarith [hadd1, hadd2, hp1, hp2, hp3, hcb]
  -- Deduce `supSliceL1 (blockCumulantFlatFun m r) ≤ M_b` by triangle inequality:
  have hm_bd : supSliceL1 hJ₀ (blockCumulantFlatFun J₀ m r) ≤ M_b := by
    have hrew : blockCumulantFlatFun J₀ m r = fun αs => blockCumulantFlatCent hl hJ₀ r αs +
        (blockCumulantFlatFun J₀ m r αs - blockCumulantFlatCent hl hJ₀ r αs) := funext fun _ => by ring
    rw [hrew]
    have hadd := supSliceL1_add_le hJ₀ (blockCumulantFlatCent hl hJ₀ r)
      (fun αs => blockCumulantFlatFun J₀ m r αs - blockCumulantFlatCent hl hJ₀ r αs)
    have h1 : (J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1 := by
      have hinv1 : (J₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ₀_ge1
      calc _ ≤ 1 * 1 := mul_le_mul hinv1 hdisc_le1 (coarseArrayDiscrepancy_nonneg _ _ _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : C_b * (coarseMeshDiam hl hJ₀) ^ 2 ≤ C_b * (quantileWidthConst hl) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coarseMeshDiam_nonneg hl hJ₀) hd0_le 2) hCb_pos.le
    dsimp only [M_b]; linarith
  exact ⟨hm_bd, hcent_bd.trans (by dsimp only [M_b]; linarith [mul_nonneg hCb_pos.le (sq_nonneg (quantileWidthConst hl))]), hdiff_bd⟩

/-- **Master Zero-`J₀`-Loss Kreweras-Collapsed Discrepancy (Both Free AND 2-Pinned!) for ALL `k + 1 ≤ 12`:**
for every `T : RootedCactus (k + 1)` (`k + 1 ≤ 12`):
1. Free average (`(J₀⁻¹)^{krewLen T} ∑_β ‖cumulantProdFlat - cumulantProdFlatCent‖ ≤ C * (J₀⁻¹ * ε_arr + d₀²)`),
2. 2-pinned average (`(J₀⁻¹)^{krewLen T - 2} ∑_{β : β c₀ = α₀, β c₁ = α₁} ‖·‖ ≤ C * (ε_arr + J₀ * d₀²)`
   whenever `c₀ = krewIdx T 0` and `c₁ ≠ c₀`)! -/
theorem cumulantProdFlat_sub_cent_krew_bounds {lam : ℝ} (hl : 0 < lam) :
    ∃ C_krew M_krew : ℝ, 0 < C_krew ∧ 0 < M_krew ∧
      ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
        (_hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
        (_hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
        {k : ℕ} (_hk : k + 1 ≤ 12) (T : RootedCactus (k + 1)),
        (((J₀ : ℝ)⁻¹ ^ (krewLen T)) *
          ∑ β : Fin (krewLen T) → Fin J₀,
            ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T)‖ ≤ M_krew) ∧
        (((J₀ : ℝ)⁻¹ ^ (krewLen T)) *
          ∑ β : Fin (krewLen T) → Fin J₀,
            ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ ≤
          C_krew * ((J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            (coarseMeshDiam hl hJ₀) ^ 2)) ∧
        (∀ (c₁ : Fin (krewLen T)), c₁ ≠ krewIdx T 0 → ∀ (α₀ α₁ : Fin J₀),
          ((J₀ : ℝ)⁻¹ ^ (krewLen T - 2)) *
            ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ =>
                β (krewIdx T 0) = α₀ ∧ β c₁ = α₁),
              ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ ≤
            C_krew * (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
              (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2)) := by
  obtain ⟨M_b, C_b, hMb1, hCb_pos, hb⟩ := blockCumulantFlat_sub_cent_supSliceL1_le hl
  refine ⟨12 * M_b ^ 12 * max 1 C_b, M_b ^ 12, by positivity, by positivity,
    fun {J₀} hJ₀ m hm1 hdisc_le1 {k} hk T => ?_⟩
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hfm_eq : ∀ αs : Fin (k + 1) → Fin J₀,
      cactusBlockProd (blockCumulantFlatFun J₀ m) T αs = cumulantProdFlat J₀ m T αs := fun αs => by
    rw [cactusBlockProd_eq_prod_blockSet, cumulantProdFlat_eq_prod_blockSet]
    rfl
  have hfc_eq : ∀ αs : Fin (k + 1) → Fin J₀,
      cactusBlockProd (blockCumulantFlatCent hl hJ₀) T αs = cumulantProdFlatCent hl hJ₀ T αs := fun αs =>
    cactusBlockProd_eq_prod_blockSet _ T αs
  have hM_le : M_b ^ (k + 1) ≤ M_b ^ 12 := pow_le_pow_right₀ hMb1 hk
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast hk
  -- 1. Uniform `krewL1` bound on `cumulantProdFlat J₀ m T`:
  have hbd_m : ((J₀ : ℝ)⁻¹ ^ (krewLen T)) *
      ∑ β : Fin (krewLen T) → Fin J₀, ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T)‖ ≤ M_b ^ 12 := by
    have hsl := supSliceL1_flatCactusProd_le hJ₀ (blockCumulantFlatFun J₀ m) hMb1
      (fun r hr1 hr12 => (hb hJ₀ m hm1 hdisc_le1 r hr1 hr12).1) hk T
    -- Average `sliceL1` over `α₀ : Fin J₀`!
    have hpart : (∑ β : Fin (krewLen T) → Fin J₀, ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T)‖) =
        ∑ α₀ : Fin J₀, ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀),
          ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T)‖ :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0)) (fun _ _ => Finset.mem_univ _) _).symm
    have hkp : 1 ≤ krewLen T := krewLen_pos T
    have hpow_k : (J₀ : ℝ)⁻¹ ^ krewLen T = (J₀ : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ ^ (krewLen T - 1) := by
      conv_lhs => rw [show krewLen T = 1 + (krewLen T - 1) by omega]
      rw [pow_add, pow_one]
    rw [hpart, hpow_k, mul_assoc, Finset.mul_sum]
    have hslice : ∀ α₀ : Fin J₀,
        (J₀ : ℝ)⁻¹ ^ (krewLen T - 1) *
          ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀),
            ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T)‖ ≤ M_b ^ 12 := fun α₀ => by
      have h1 := sliceL1_flatCactusProd_sub_eq_krew hJ₀ (blockCumulantFlatFun J₀ m)
        (fun r (_ : Fin r → Fin J₀) => (0 : ℂ)) T α₀
      have h0p : ∀ αs : Fin (k + 1) → Fin J₀,
          flatCactusProd (fun r (_ : Fin r → Fin J₀) => (0 : ℂ)) T αs = 0 := fun αs => by
        cases T with
        | node V h0 ch => simp [flatCactusProd, treeProd]
      have h0b : ∀ αs : Fin (k + 1) → Fin J₀,
          cactusBlockProd (fun r (_ : Fin r → Fin J₀) => (0 : ℂ)) T αs = 0 := fun αs => by
        cases T with
        | node V h0 ch => simp [cactusBlockProd]
      simp only [h0p, h0b, sub_zero, hfm_eq] at h1
      rw [← h1]
      exact (sliceL1_le_supSliceL1 hJ₀ _ α₀).trans (hsl.trans hM_le)
    calc (J₀ : ℝ)⁻¹ * ∑ α₀ : Fin J₀, _
        ≤ (J₀ : ℝ)⁻¹ * ∑ _α₀ : Fin J₀, M_b ^ 12 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α₀ _ => hslice α₀) (by positivity)
      _ = M_b ^ 12 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hJ₀p.ne', one_mul]
  -- 2. `supSliceL1` difference bound:
  let δ := (J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + C_b * (coarseMeshDiam hl hJ₀) ^ 2
  have hδ_nn : 0 ≤ δ := add_nonneg (mul_nonneg (by positivity) (coarseArrayDiscrepancy_nonneg _ _ _)) (by positivity)
  have hsub_sl : supSliceL1 hJ₀ (fun αs => flatCactusProd (blockCumulantFlatFun J₀ m) T αs -
        flatCactusProd (blockCumulantFlatCent hl hJ₀) T αs) ≤ ((k + 1 : ℕ) : ℝ) * M_b ^ (k + 1) * δ :=
    supSliceL1_flatCactusProd_sub_le hJ₀ (blockCumulantFlatFun J₀ m) (blockCumulantFlatCent hl hJ₀) hMb1 hδ_nn
      (fun r hr1 hr12 => (hb hJ₀ m hm1 hdisc_le1 r hr1 hr12).1)
      (fun r hr1 hr12 => (hb hJ₀ m hm1 hdisc_le1 r hr1 hr12).2.1)
      (fun r hr1 hr12 => (hb hJ₀ m hm1 hdisc_le1 r hr1 hr12).2.2) hk T
  have hδ_le : δ ≤ max 1 C_b * ((J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
      (coarseMeshDiam hl hJ₀) ^ 2) := by
    dsimp only [δ]
    have h1 : (1 : ℝ) ≤ max 1 C_b := le_max_left _ _
    have h2 : C_b ≤ max 1 C_b := le_max_right _ _
    have ha : (J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤
        max 1 C_b * ((J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀)) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) (coarseArrayDiscrepancy_nonneg _ _ _)) h1
    have hb' : C_b * (coarseMeshDiam hl hJ₀) ^ 2 ≤ max 1 C_b * (coarseMeshDiam hl hJ₀) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    linarith
  have hsub_le_C : ((k + 1 : ℕ) : ℝ) * M_b ^ (k + 1) * δ ≤
      12 * M_b ^ 12 * max 1 C_b * ((J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
        (coarseMeshDiam hl hJ₀) ^ 2) := by
    calc ((k + 1 : ℕ) : ℝ) * M_b ^ (k + 1) * δ
        ≤ 12 * M_b ^ 12 * (max 1 C_b * ((J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            (coarseMeshDiam hl hJ₀) ^ 2)) :=
          mul_le_mul (mul_le_mul hk_le hM_le (by positivity) (by norm_num)) hδ_le hδ_nn (by positivity)
      _ = _ := by ring
  refine ⟨hbd_m, ?_, ?_⟩
  · -- Free average = `J₀⁻¹ ∑_{α₀} sliceL1 α₀ ≤ supSliceL1`:
    have hpart : (∑ β : Fin (krewLen T) → Fin J₀,
          ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖) =
        ∑ α₀ : Fin J₀, ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀),
          ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0)) (fun _ _ => Finset.mem_univ _) _).symm
    have hkp : 1 ≤ krewLen T := krewLen_pos T
    have hpow_k : (J₀ : ℝ)⁻¹ ^ krewLen T = (J₀ : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ ^ (krewLen T - 1) := by
      conv_lhs => rw [show krewLen T = 1 + (krewLen T - 1) by omega]
      rw [pow_add, pow_one]
    rw [hpart, hpow_k, mul_assoc, Finset.mul_sum]
    have hrow : ∀ α₀ : Fin J₀,
        (J₀ : ℝ)⁻¹ ^ (krewLen T - 1) *
          ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀),
            ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖ ≤
          12 * M_b ^ 12 * max 1 C_b * ((J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            (coarseMeshDiam hl hJ₀) ^ 2) := fun α₀ => by
      have h1 := sliceL1_flatCactusProd_sub_eq_krew hJ₀ (blockCumulantFlatFun J₀ m) (blockCumulantFlatCent hl hJ₀) T α₀
      simp only [hfm_eq, hfc_eq] at h1
      rw [← h1]
      exact (sliceL1_le_supSliceL1 hJ₀ _ α₀).trans (hsub_sl.trans hsub_le_C)
    calc (J₀ : ℝ)⁻¹ * ∑ α₀ : Fin J₀, _
        ≤ (J₀ : ℝ)⁻¹ * ∑ _α₀ : Fin J₀, (12 * M_b ^ 12 * max 1 C_b * _) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α₀ _ => hrow α₀) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hJ₀p.ne', one_mul]
  · -- 2-pinned average `≤ J₀ * sliceL1 α₀ ≤ J₀ * supSliceL1`!
    intro c₁ hc₁ α₀ α₁
    have hk2 : 2 ≤ krewLen T := by
      have hne : c₁.val ≠ (krewIdx T 0).val := fun h => hc₁ (Fin.ext h)
      have := c₁.isLt; have := (krewIdx T 0).isLt; omega
    have hsub_f : Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀ ∧ β c₁ = α₁) ⊆
        Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀) := by
      intro β hβ; rw [Finset.mem_filter] at hβ ⊢; exact ⟨hβ.1, hβ.2.1⟩
    have h1 := sliceL1_flatCactusProd_sub_eq_krew hJ₀ (blockCumulantFlatFun J₀ m) (blockCumulantFlatCent hl hJ₀) T α₀
    simp only [hfm_eq, hfc_eq] at h1
    have hpow : (J₀ : ℝ)⁻¹ ^ (krewLen T - 2) = (J₀ : ℝ) * (J₀ : ℝ)⁻¹ ^ (krewLen T - 1) := by
      rw [show krewLen T - 1 = 1 + (krewLen T - 2) by omega, pow_add, pow_one, ← mul_assoc,
        mul_inv_cancel₀ hJ₀p.ne', one_mul]
    let gdiff (β : Fin (krewLen T) → Fin J₀) : ℝ :=
      ‖cumulantProdFlat J₀ m T (β ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β ∘ krewIdx T)‖
    rw [hpow, mul_assoc]
    have hsum_le : (∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀ ∧ β c₁ = α₁), gdiff β) ≤
        ∑ β ∈ Finset.univ.filter (fun β : Fin (krewLen T) → Fin J₀ => β (krewIdx T 0) = α₀), gdiff β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_f fun _ _ _ => norm_nonneg _
    calc (J₀ : ℝ) * ((J₀ : ℝ)⁻¹ ^ (krewLen T - 1) * ∑ β ∈ Finset.univ.filter (fun β => β (krewIdx T 0) = α₀ ∧ β c₁ = α₁), gdiff β)
        ≤ (J₀ : ℝ) * ((J₀ : ℝ)⁻¹ ^ (krewLen T - 1) * ∑ β ∈ Finset.univ.filter (fun β => β (krewIdx T 0) = α₀), gdiff β) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hJ₀p.le
      _ = (J₀ : ℝ) * sliceL1 hJ₀ (fun αs => flatCactusProd (blockCumulantFlatFun J₀ m) T αs -
            flatCactusProd (blockCumulantFlatCent hl hJ₀) T αs) α₀ := by rw [← h1]
      _ ≤ (J₀ : ℝ) * (12 * M_b ^ 12 * max 1 C_b * ((J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            (coarseMeshDiam hl hJ₀) ^ 2)) :=
          mul_le_mul_of_nonneg_left ((sliceL1_le_supSliceL1 hJ₀ _ α₀).trans (hsub_sl.trans hsub_le_C)) hJ₀p.le
      _ = 12 * M_b ^ 12 * max 1 C_b * (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2) := by
          field_simp [hJ₀p.ne']

/-! #### Part 4C: Smooth `HsKJet2` Decomposition of `flatA`, `flatGammaSymm`, `symAlpha`, `symBeta` on `u ≠ v` -/

/-- Helper: iterated mode-`0` `contractOpN0` over `r` consecutive pairs `(x, y)` (so `2 * r + m → m`). -/
def iterContractOpN0 {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (τ b : ℝ) : ∀ (r : ℕ) {m : ℕ}, ((Fin (2 * r + m) → ℕ) → ℂ) → ((Fin m → ℕ) → ℂ)
  | 0, m, F => hsKReindex (finCongr (by omega) : Fin m ≃ Fin (2 * 0 + m)) F
  | r + 1, m, F =>
      let F' : (Fin ((2 * r + m) + 2) → ℕ) → ℂ :=
        hsKReindex (finCongr (by omega)) F
      iterContractOpN0 hl hJ₀ hJ τ b r (contractOpN0 hl hJ₀ hJ τ b F')

/-- Helper: iterated mode-`0` `contractOpM0` over `r` coordinates `β : Fin r → Fin J₀` (`r + m → m`). -/
def iterContractOpM0 {lam : ℝ} (hl : 0 < lam) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (τ b : ℝ) : ∀ (r : ℕ) {m : ℕ}, (Fin r → Fin J₀) → ((Fin (r + m) → ℕ) → ℂ) → ((Fin m → ℕ) → ℂ)
  | 0, m, _, F => hsKReindex (finCongr (by omega) : Fin m ≃ Fin (0 + m)) F
  | r + 1, m, β, F =>
      let F' : (Fin ((r + m) + 1) → ℕ) → ℂ :=
        hsKReindex (finCongr (by omega)) F
      iterContractOpM0 hl hJ₀ hJ τ b r (fun i => β i.succ) (contractOpM0 hl hJ₀ hJ τ b (β 0) F')

theorem iterContractOpN0_bound {lam : ℝ} (hl : 0 < lam) {J₀ J s : ℕ} (hs : 3 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} {B_N0 : ℝ} (hBN0 : 0 ≤ B_N0)
    (hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
      hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G) :
    ∀ (r m : ℕ) {F : (Fin (2 * r + m) → ℕ) → ℂ} (_hF : IsHsK s F),
      IsHsK s (iterContractOpN0 hl hJ₀ hJ τ b r F) ∧
      hsKNorm s (iterContractOpN0 hl hJ₀ hJ τ b r F) ≤ B_N0 ^ r * hsKNorm s F ∧
      ∀ (zs : Fin m → ℝ), (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam (iterContractOpN0 hl hJ₀ hJ τ b r F) zs =
          ∑ us : Fin r → Fin J₀ × Fin J,
            (∏ i : Fin r, ((wtPM_pos hl hJ₀ hJ τ b (us i) : ℝ) : ℂ)) *
            hsKEval lam F (fun idx : Fin (2 * r + m) =>
              if hlt : idx.val < 2 * r then
                if idx.val % 2 = 0 then coarseCentroid hl hJ₀ (us ⟨idx.val / 2, by omega⟩).1
                else newCellRep hl hJ (us ⟨idx.val / 2, by omega⟩).2
              else zs ⟨idx.val - 2 * r, by omega⟩)
  | 0, m, F, hF => by
    let e0 : Fin m ≃ Fin (2 * 0 + m) := finCongr (by omega)
    have hF' := hsK_reindex s e0 hF
    refine ⟨hF'.1, ?_, fun zs _ => ?_⟩
    · simp only [iterContractOpN0, pow_zero, one_mul]; exact hF'.2.le
    · simp only [iterContractOpN0, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rw [hsKEval_reindex]
      exact congrArg (hsKEval lam F) (funext fun idx => by rw [dif_neg (by omega)]; exact congrArg zs (Fin.ext (by simp [e0])))
  | r + 1, m, F, hF => by
    let e : Fin ((2 * r + m) + 2) ≃ Fin (2 * (r + 1) + m) := finCongr (by omega)
    let F' := hsKReindex e F
    have hF' := hsK_reindex s e hF
    have hstep_lift := liftOp2_hsK_bound (opN hl hJ₀ hJ τ b 0) hBN0 hopN0 hF'.1
    have hstep := hsK_sliceZero_bound s hstep_lift.1
    have hih := iterContractOpN0_bound hl hs hJ₀ hJ hBN0 hopN0 r m hstep.1
    refine ⟨hih.1, ?_, fun zs hzs => ?_⟩
    · calc hsKNorm s (iterContractOpN0 hl hJ₀ hJ τ b (r + 1) F)
          ≤ B_N0 ^ r * hsKNorm s (contractOpN0 hl hJ₀ hJ τ b F') := hih.2.1
        _ ≤ B_N0 ^ r * (B_N0 * hsKNorm s F') :=
            mul_le_mul_of_nonneg_left (hstep.2.trans hstep_lift.2) (pow_nonneg hBN0 r)
        _ = B_N0 ^ (r + 1) * hsKNorm s F := by rw [hF'.2, pow_succ]; ring
    · dsimp only [iterContractOpN0]
      change hsKEval lam (iterContractOpN0 hl hJ₀ hJ τ b r (hsKSliceZero (liftOp2 (opN hl hJ₀ hJ τ b 0) F'))) zs = _
      rw [hih.2.2 zs hzs]
      -- Each `hsKEval (contractOpN0 F') ...` expands to `∑ u0, wtPM_pos u0 * hsKEval F' (cons x0 (cons y0 ...))`!
      have hsplit : ∀ us : Fin r → Fin J₀ × Fin J,
          hsKEval lam (contractOpN0 hl hJ₀ hJ τ b F') (fun idx : Fin (2 * r + m) =>
            if hlt : idx.val < 2 * r then
              if idx.val % 2 = 0 then coarseCentroid hl hJ₀ (us ⟨idx.val / 2, by omega⟩).1
              else newCellRep hl hJ (us ⟨idx.val / 2, by omega⟩).2
            else zs ⟨idx.val - 2 * r, by omega⟩) =
          ∑ u₀ : Fin J₀ × Fin J, ((wtPM_pos hl hJ₀ hJ τ b u₀ : ℝ) : ℂ) *
            hsKEval lam F (fun idx : Fin (2 * (r + 1) + m) =>
              if hlt : idx.val < 2 * (r + 1) then
                if idx.val % 2 = 0 then coarseCentroid hl hJ₀ ((Fin.cons u₀ us : Fin (r + 1) → Fin J₀ × Fin J) ⟨idx.val / 2, by omega⟩).1
                else newCellRep hl hJ ((Fin.cons u₀ us : Fin (r + 1) → Fin J₀ × Fin J) ⟨idx.val / 2, by omega⟩).2
              else zs ⟨idx.val - 2 * (r + 1), by omega⟩) := fun us => by
        have hmem : ∀ idx : Fin (2 * r + m),
            (if hlt : idx.val < 2 * r then
              if idx.val % 2 = 0 then coarseCentroid hl hJ₀ (us ⟨idx.val / 2, by omega⟩).1
              else newCellRep hl hJ (us ⟨idx.val / 2, by omega⟩).2
            else zs ⟨idx.val - 2 * r, by omega⟩) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun idx => by
          split_ifs
          · exact coarseCentroid_mem hl hJ₀ _
          · exact newCellRep_mem hl hJ _
          · exact hzs _
        rw [contractOpN0_eval hl (by omega) hJ₀ hJ τ b hF'.1 hmem, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α₀ _ => Finset.sum_congr rfl fun a₀ _ => ?_
        congr 1; rw [hsKEval_reindex]
        congr 1; funext idx
        dsimp only [Function.comp_apply]
        by_cases h0 : idx.val = 0
        · have he0 : e.symm idx = 0 := Fin.ext (by simp [e, h0])
          rw [he0, Fin.cons_zero, dif_pos (by omega), if_pos (by omega)]
          have : (⟨idx.val / 2, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp [h0])
          simp [this]
        · by_cases h1 : idx.val = 1
          · have he1 : e.symm idx = (0 : Fin ((2 * r + m) + 1)).succ := Fin.ext (by simp [e, h1])
            rw [he1, Fin.cons_succ, Fin.cons_zero, dif_pos (by omega), if_neg (by omega)]
            have : (⟨idx.val / 2, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp [h1])
            simp [this]
          · have hge2 : 2 ≤ idx.val := by omega
            have he2 : e.symm idx = (⟨idx.val - 2, by omega⟩ : Fin (2 * r + m)).succ.succ := Fin.ext (by simp [e]; omega)
            rw [he2, Fin.cons_succ, Fin.cons_succ]
            dsimp only
            by_cases hlt : idx.val < 2 * (r + 1)
            · rw [dif_pos (by omega), dif_pos hlt]
              have hmod : (idx.val - 2) % 2 = idx.val % 2 := by omega
              have hdiv : (⟨idx.val / 2, by omega⟩ : Fin (r + 1)) = (⟨(idx.val - 2) / 2, by omega⟩ : Fin r).succ :=
                Fin.ext (by simp; omega)
              rw [hmod, hdiv, Fin.cons_succ]
            · rw [dif_neg (by omega), dif_neg hlt]
              congr 1; apply Fin.ext; dsimp only; omega
      unfold contractOpN0 at hsplit
      trans ∑ us : Fin r → Fin J₀ × Fin J, ∑ u₀ : Fin J₀ × Fin J,
          (∏ i : Fin r, ((wtPM_pos hl hJ₀ hJ τ b (us i) : ℝ) : ℂ)) *
          (((wtPM_pos hl hJ₀ hJ τ b u₀ : ℝ) : ℂ) *
            hsKEval lam F (fun idx : Fin (2 * (r + 1) + m) =>
              if hlt : idx.val < 2 * (r + 1) then
                if idx.val % 2 = 0 then coarseCentroid hl hJ₀ ((Fin.cons u₀ us : Fin (r + 1) → Fin J₀ × Fin J) ⟨idx.val / 2, by omega⟩).1
                else newCellRep hl hJ ((Fin.cons u₀ us : Fin (r + 1) → Fin J₀ × Fin J) ⟨idx.val / 2, by omega⟩).2
              else zs ⟨idx.val - 2 * (r + 1), by omega⟩))
      · refine Finset.sum_congr rfl fun us _ => ?_
        rw [hsplit us, Finset.mul_sum]
      rw [Finset.sum_comm]
      let eqv := (Fin.consEquiv (fun _ : Fin (r + 1) => Fin J₀ × Fin J))
      rw [← eqv.sum_comp, Fintype.sum_prod_type (α₁ := Fin J₀ × Fin J) (α₂ := Fin r → Fin J₀ × Fin J)]
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun us _ => ?_
      simp only [eqv, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

theorem iterContractOpM0_bound {lam : ℝ} (hl : 0 < lam) {J₀ J s : ℕ} (hs : 3 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} {B_M0 : ℝ} (hBM0 : 0 ≤ B_M0)
    (hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
      hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f) :
    ∀ (r m : ℕ) (β : Fin r → Fin J₀) {F : (Fin (r + m) → ℕ) → ℂ} (_hF : IsHsK s F),
      IsHsK s (iterContractOpM0 hl hJ₀ hJ τ b r β F) ∧
      hsKNorm s (iterContractOpM0 hl hJ₀ hJ τ b r β F) ≤ B_M0 ^ r * hsKNorm s F ∧
      ∀ (zs : Fin m → ℝ), (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam (iterContractOpM0 hl hJ₀ hJ τ b r β F) zs =
          ∑ as : Fin r → Fin J,
            (∏ i : Fin r, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β i, as i) : ℝ) : ℂ)) *
            hsKEval lam F (fun idx : Fin (r + m) =>
              if hlt : idx.val < r then newCellRep hl hJ (as ⟨idx.val, hlt⟩)
              else zs ⟨idx.val - r, by omega⟩)
  | 0, m, _, F, hF => by
    let e0 : Fin m ≃ Fin (0 + m) := finCongr (by omega)
    have hF' := hsK_reindex s e0 hF
    refine ⟨hF'.1, ?_, fun zs _ => ?_⟩
    · simp only [iterContractOpM0, pow_zero, one_mul]; exact hF'.2.le
    · simp only [iterContractOpM0, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rw [hsKEval_reindex]
      exact congrArg (hsKEval lam F) (funext fun idx => by rw [dif_neg (by omega)]; exact congrArg zs (Fin.ext (by simp [e0])))
  | r + 1, m, β, F, hF => by
    let e : Fin ((r + m) + 1) ≃ Fin ((r + 1) + m) := finCongr (by omega)
    let F' := hsKReindex e F
    have hF' := hsK_reindex s e hF
    have hstep_lift := liftOp1_hsK_bound (opM hl hJ₀ hJ τ b 0 (β 0)) hBM0 (hopM0 (β 0)) hF'.1
    have hstep := hsK_sliceZero_bound s hstep_lift.1
    have hih := iterContractOpM0_bound hl hs hJ₀ hJ hBM0 hopM0 r m (fun i => β i.succ) hstep.1
    refine ⟨hih.1, ?_, fun zs hzs => ?_⟩
    · calc hsKNorm s (iterContractOpM0 hl hJ₀ hJ τ b (r + 1) β F)
          ≤ B_M0 ^ r * hsKNorm s (contractOpM0 hl hJ₀ hJ τ b (β 0) F') := hih.2.1
        _ ≤ B_M0 ^ r * (B_M0 * hsKNorm s F') :=
            mul_le_mul_of_nonneg_left (hstep.2.trans hstep_lift.2) (pow_nonneg hBM0 r)
        _ = B_M0 ^ (r + 1) * hsKNorm s F := by rw [hF'.2, pow_succ]; ring
    · dsimp only [iterContractOpM0]
      change hsKEval lam (iterContractOpM0 hl hJ₀ hJ τ b r (fun i => β i.succ) (hsKSliceZero (liftOp1 (opM hl hJ₀ hJ τ b 0 (β 0)) F'))) zs = _
      rw [hih.2.2 zs hzs]
      have hsplit : ∀ as : Fin r → Fin J,
          hsKEval lam (contractOpM0 hl hJ₀ hJ τ b (β 0) F') (fun idx : Fin (r + m) =>
            if hlt : idx.val < r then newCellRep hl hJ (as ⟨idx.val, hlt⟩)
            else zs ⟨idx.val - r, by omega⟩) =
          ∑ a₀ : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β 0, a₀) : ℝ) : ℂ) *
            hsKEval lam F (fun idx : Fin ((r + 1) + m) =>
              if hlt : idx.val < r + 1 then newCellRep hl hJ ((Fin.cons a₀ as : Fin (r + 1) → Fin J) ⟨idx.val, hlt⟩)
              else zs ⟨idx.val - (r + 1), by omega⟩) := fun as => by
        have hmem : ∀ idx : Fin (r + m),
            (if hlt : idx.val < r then newCellRep hl hJ (as ⟨idx.val, hlt⟩)
             else zs ⟨idx.val - r, by omega⟩) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun idx => by
          split_ifs; exact newCellRep_mem hl hJ _; exact hzs _
        rw [contractOpM0_eval hl (by omega) hJ₀ hJ τ b (β 0) hF'.1 hmem]
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        congr 1; rw [hsKEval_reindex]; congr 1; funext idx
        dsimp only [Function.comp_apply]
        by_cases h0 : idx.val = 0
        · have he0 : e.symm idx = 0 := Fin.ext (by simp [e, h0])
          rw [he0, Fin.cons_zero, dif_pos (by omega)]
          have : (⟨idx.val, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext h0
          simp [this]
        · have he1 : e.symm idx = (⟨idx.val - 1, by omega⟩ : Fin (r + m)).succ := Fin.ext (by simp [e]; omega)
          rw [he1, Fin.cons_succ]
          dsimp only
          by_cases hlt : idx.val < r + 1
          · rw [dif_pos (by omega), dif_pos hlt]
            have hidx_eq : (⟨idx.val, hlt⟩ : Fin (r + 1)) = (⟨idx.val - 1, by omega⟩ : Fin r).succ := Fin.ext (by simp; omega)
            rw [hidx_eq, Fin.cons_succ]
          · rw [dif_neg (by omega), dif_neg hlt]; congr 1; apply Fin.ext; dsimp only; omega
      unfold contractOpM0 at hsplit
      trans ∑ as : Fin r → Fin J, ∑ a₀ : Fin J,
          (∏ i : Fin r, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β i.succ, as i) : ℝ) : ℂ)) *
          ((((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β 0, a₀) : ℝ) : ℂ) *
            hsKEval lam F (fun idx : Fin ((r + 1) + m) =>
              if hlt : idx.val < r + 1 then newCellRep hl hJ ((Fin.cons a₀ as : Fin (r + 1) → Fin J) ⟨idx.val, hlt⟩)
              else zs ⟨idx.val - (r + 1), by omega⟩))
      · refine Finset.sum_congr rfl fun as _ => ?_
        rw [hsplit as, Finset.mul_sum]
      rw [Finset.sum_comm]
      let eqv := (Fin.consEquiv (fun _ : Fin (r + 1) => Fin J))
      rw [← eqv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun as _ => ?_
      simp only [eqv, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

/-- Helper: given `c₀ ≠ c₁` in `Fin K`, construct an explicit equivalence `Fin (K - 2 + 2) ≃ Fin K`
mapping the last two slots `K - 2` and `K - 2 + 1` to `c₀` and `c₁` respectively. -/
def twoPinEquiv {K : ℕ} (c₀ c₁ : Fin K) (hne : c₀ ≠ c₁) : Fin ((K - 2) + 2) ≃ Fin K := by
  have hK2 : 2 ≤ K := by
    have : c₀.val ≠ c₁.val := fun h => hne (Fin.ext h)
    have := c₀.isLt; have := c₁.isLt; omega
  let S : Finset (Fin K) := (Finset.univ.erase c₀).erase c₁
  have hScard : S.card = K - 2 := by
    have hc1_mem : c₁ ∈ (Finset.univ : Finset (Fin K)).erase c₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hc1_mem, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
    omega
  let eS : Fin (K - 2) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let toF : Fin ((K - 2) + 2) → Fin K := fun i =>
    if hlt : i.val < K - 2 then (eS ⟨i.val, hlt⟩).val
    else if i.val = K - 2 then c₀ else c₁
  have hinj : Function.Injective toF := fun a b hab => by
    dsimp only [toF] at hab
    by_cases ha : a.val < K - 2 <;> by_cases hb : b.val < K - 2
    · rw [dif_pos ha, dif_pos hb] at hab
      have h1 := eS.injective (Subtype.ext hab)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    · rw [dif_pos ha, dif_neg hb] at hab
      have hm := (eS ⟨a.val, ha⟩).2
      split_ifs at hab
      · rw [hab] at hm; exact absurd (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (not_not.mpr rfl)
      · rw [hab] at hm; exact absurd (Finset.mem_erase.mp hm).1 (not_not.mpr rfl)
    · rw [dif_neg ha, dif_pos hb] at hab
      have hm := (eS ⟨b.val, hb⟩).2
      split_ifs at hab
      · rw [← hab] at hm; exact absurd (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (not_not.mpr rfl)
      · rw [← hab] at hm; exact absurd (Finset.mem_erase.mp hm).1 (not_not.mpr rfl)
    · rw [dif_neg ha, dif_neg hb] at hab
      by_cases ha0 : a.val = K - 2 <;> by_cases hb0 : b.val = K - 2
      · exact Fin.ext (ha0.trans hb0.symm)
      · rw [if_pos ha0, if_neg hb0] at hab; exact absurd hab hne
      · rw [if_neg ha0, if_pos hb0] at hab; exact absurd hab.symm hne
      · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  have hbij : Function.Bijective toF :=
    (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, by simp; omega⟩
  exact Equiv.ofBijective toF hbij

theorem twoPinEquiv_c0 {K : ℕ} (c₀ c₁ : Fin K) (hne : c₀ ≠ c₁) :
    twoPinEquiv c₀ c₁ hne ⟨K - 2, by omega⟩ = c₀ := by
  unfold twoPinEquiv; simp

theorem twoPinEquiv_c1 {K : ℕ} (c₀ c₁ : Fin K) (hne : c₀ ≠ c₁) :
    twoPinEquiv c₀ c₁ hne ⟨K - 2 + 1, by omega⟩ = c₁ := by
  unfold twoPinEquiv; simp

theorem twoPinEquiv_ne_c0_c1 {K : ℕ} (c₀ c₁ : Fin K) (hne : c₀ ≠ c₁) (q : Fin (K - 2)) :
    twoPinEquiv c₀ c₁ hne ⟨q.val, by omega⟩ ≠ c₀ ∧ twoPinEquiv c₀ c₁ hne ⟨q.val, by omega⟩ ≠ c₁ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (twoPinEquiv c₀ c₁ hne).injective (h.trans (twoPinEquiv_c0 c₀ c₁ hne).symm)
    have h2 := congrArg Fin.val h1; dsimp only at h2; omega
  · have h1 := (twoPinEquiv c₀ c₁ hne).injective (h.trans (twoPinEquiv_c1 c₀ c₁ hne).symm)
    have h2 := congrArg Fin.val h1; dsimp only at h2; omega

/-- **Generic 2-Pinned Cactus Decomposition (`flatA` at `k = 3`, `flatGammaRaw` at `k = 5`):**
for any `T : RootedCactus (k + 1)` (`k + 1 ≤ 12`) with `¬ SameKreweras T 0 i₁` and any `F_hsK : HsK s (k + 1)`,
splits the `(p u * p v)⁻¹`-normalized sum over `xs : xs 0 = u ∧ xs i₁ = v` into:
- `Main : HsK s 4` of `(x_u, x_v, y_u, y_v)` with `O((1 + B_N0)^r * hsKNorm F_hsK)` norm (ZERO `h`, ZERO `θ⁻¹`, ZERO `J₀`),
- `Err α_u α_v : HsK s 2` of `(y_u, y_v)` with `O((1 + B_M0)^r * (ε_arr + J₀ d₀²) * hsKNorm F_hsK)` norm uniformly in `(α_u, α_v)`! -/
theorem twoPinnedCactus_decomp {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s)
    {k : ℕ} (hk : k + 1 ≤ 12) (i₁ : Fin (k + 1)) (T : RootedCactus (k + 1))
    (hns : ¬ SameKreweras T 0 i₁) :
    ∃ C_main C_err : ℝ, 0 < C_main ∧ 0 < C_err ∧
      ∀ {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
        1 ≤ τ → 0 < b → τ * b ≤ 1 →
        ∀ (m : List (Fin J₀) → ℂ)
          (_hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
          (_hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
          {B_N0 B_M0 : ℝ} (_hBN0 : 0 ≤ B_N0) (_hBM0 : 0 ≤ B_M0)
          (_hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
            hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G)
          (_hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
            hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f)
          {F : (Fin (k + 1) → ℕ) → ℂ} (_hF : IsHsK s F),
        ∃ (Main : (Fin 4 → ℕ) → ℂ) (Err : Fin J₀ → Fin J₀ → (Fin 2 → ℕ) → ℂ),
          IsHsK s Main ∧
          hsKNorm s Main ≤ C_main * B_N0 ^ (krewLen T - 2) * hsKNorm s F ∧
          (∀ α_u α_v, IsHsK s (Err α_u α_v) ∧
            hsKNorm s (Err α_u α_v) ≤ C_err * B_M0 ^ (krewLen T - 2) *
              (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2) *
              hsKNorm s F) ∧
          (∀ u v : Fin J₀ × Fin J, u ≠ v →
            (((wtPM_pos hl hJ₀ hJ τ b u * wtPM_pos hl hJ₀ hJ τ b v : ℝ) : ℂ))⁻¹ *
              ∑ xs ∈ Finset.univ.filter (fun xs : Fin (k + 1) → Fin J₀ × Fin J => xs 0 = u ∧ xs i₁ = v),
                hsKEval lam F (fun j => newCellRep hl hJ (xs j).2) *
                cumulantProdFlat J₀ m T (fun j => (xs j).1) *
                ((krewerasBlocks T).map fun B => krewerasBlockWeight (wtPM_pos hl hJ₀ hJ τ b) xs B).prod =
              hsKEval lam Main ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ v.1, newCellRep hl hJ u.2, newCellRep hl hJ v.2] +
              hsKEval lam (Err u.1 v.1) ![newCellRep hl hJ u.2, newCellRep hl hJ v.2]) := by
  let K := krewLen T
  let c₀ : Fin K := krewIdx T 0
  let c₁ : Fin K := krewIdx T i₁
  have hne : c₀ ≠ c₁ := fun h => hns ((krewIdx_eq_iff T 0 i₁).mp h)
  let r : ℕ := K - 2
  have hK2 : 2 ≤ K := by
    have : c₀.val ≠ c₁.val := fun h => hne (Fin.ext h)
    have := c₀.isLt; have := c₁.isLt; omega
  let eT : Fin (r + 2) ≃ Fin K := twoPinEquiv c₀ c₁ hne
  obtain ⟨M_T, hMT_pos, hCT_is, hCT_le, hCT_ev⟩ := cumulantProdFlatHsK_spec hl hs T
  obtain ⟨C_krew, _, hCk_pos, _, hkrew_bd⟩ := cumulantProdFlat_sub_cent_krew_bounds hl
  -- Pullback maps:
  -- For `Main` in `Fin (2 * r + 4)` (slots `0..2r-1`: `(x_q, y_q)` for `q < r`; `2r`: `x_u`, `2r+1`: `x_v`, `2r+2`: `y_u`, `2r+3`: `y_v`):
  let φ_x : Fin K → Fin (2 * r + 4) := fun c =>
    let idx := eT.symm c
    if hlt : idx.val < r then ⟨2 * idx.val, by omega⟩
    else if idx.val = r then ⟨2 * r, by omega⟩
    else ⟨2 * r + 1, by omega⟩
  let φ_y : Fin (k + 1) → Fin (2 * r + 4) := fun j =>
    let idx := eT.symm (krewIdx T j)
    if hlt : idx.val < r then ⟨2 * idx.val + 1, by omega⟩
    else if idx.val = r then ⟨2 * r + 2, by omega⟩
    else ⟨2 * r + 3, by omega⟩
  -- For `Err` in `Fin (r + 2)` (slots `0..r-1`: `y_q` for `q < r`; `r`: `y_u`, `r+1`: `y_v`):
  let ψ_y : Fin (k + 1) → Fin (r + 2) := fun j =>
    let idx := eT.symm (krewIdx T j)
    if hlt : idx.val < r then ⟨idx.val, by omega⟩
    else if idx.val = r then ⟨r, by omega⟩
    else ⟨r + 1, by omega⟩
  let C_main : ℝ := hsKAlgConst lam s (2 * r + 4) * (hs1AlgConst lam s) ^ K * (hs1AlgConst lam s) ^ (k + 1) * M_T
  let C_err : ℝ := C_krew * (hs1AlgConst lam s) ^ (k + 1)
  have h1s := hs1AlgConst_pos hl s
  have hKm := hsKAlgConst_pos hl s (2 * r + 4)
  refine ⟨C_main, C_err, by positivity, by positivity,
    fun {J₀ J} hJ₀ hJ {τ b} hτ hb hθ1 m hm1 hdisc_le1 {B_N0 B_M0} hBN0 hBM0 hopN0 hopM0 {F} hF => ?_⟩
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  let p := wtPM_pos hl hJ₀ hJ τ b
  -- Build `Main`:
  let G_comb : (Fin (2 * r + 4) → ℕ) → ℂ :=
    hsKMul hl (hsKPullback hl φ_x (cumulantProdFlatHsK hl T)) (hsKPullback hl φ_y F)
  have hPx := hsK_pullback_bound hl hs φ_x hCT_is
  have hPy := hsK_pullback_bound hl hs φ_y hF
  have hGcomb := hsK_mul hl hs hPx.1 hPy.1
  let Main : (Fin 4 → ℕ) → ℂ := iterContractOpN0 hl hJ₀ hJ τ b r G_comb
  have hMain := iterContractOpN0_bound hl hs hJ₀ hJ hBN0 hopN0 r 4 hGcomb.1
  -- Build `Err α_u α_v`:
  let Fy : (Fin (r + 2) → ℕ) → ℂ := hsKPullback hl ψ_y F
  have hFy := hsK_pullback_bound hl hs ψ_y hF
  let β_of (α_u α_v : Fin J₀) (β : Fin r → Fin J₀) : Fin K → Fin J₀ := fun c =>
    let idx := eT.symm c
    if hlt : idx.val < r then β ⟨idx.val, hlt⟩
    else if idx.val = r then α_u else α_v
  let Err (α_u α_v : Fin J₀) : (Fin 2 → ℕ) → ℂ := fun n =>
    ∑ β : Fin r → Fin J₀,
      (((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) *
        (cumulantProdFlat J₀ m T (β_of α_u α_v β ∘ krewIdx T) -
         cumulantProdFlatCent hl hJ₀ T (β_of α_u α_v β ∘ krewIdx T)) *
        iterContractOpM0 hl hJ₀ hJ τ b r β Fy n
  refine ⟨Main, Err, hMain.1, ?_, ?_, ?_⟩
  · -- Norm bound on `Main`:
    calc hsKNorm s Main ≤ B_N0 ^ r * hsKNorm s G_comb := hMain.2.1
      _ ≤ B_N0 ^ r * (hsKAlgConst lam s (2 * r + 4) * ((hs1AlgConst lam s) ^ K * M_T) * ((hs1AlgConst lam s) ^ (k + 1) * hsKNorm s F)) := by
          refine mul_le_mul_of_nonneg_left (hGcomb.2.trans ?_) (pow_nonneg hBN0 r)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hPx.2.trans (mul_le_mul_of_nonneg_left hCT_le (by positivity))) hKm.le)
            hPy.2 (hsKNorm_nonneg s _) (by positivity)
      _ = C_main * B_N0 ^ r * hsKNorm s F := by dsimp only [C_main]; ring
  · -- Norm bound on `Err α_u α_v`:
    intro α_u α_v
    have hterm : ∀ β : Fin r → Fin J₀,
        IsHsK s (fun n => (((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) *
          (cumulantProdFlat J₀ m T (β_of α_u α_v β ∘ krewIdx T) -
           cumulantProdFlatCent hl hJ₀ T (β_of α_u α_v β ∘ krewIdx T)) *
          iterContractOpM0 hl hJ₀ hJ τ b r β Fy n) ∧
        hsKNorm s (fun n => (((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) *
          (cumulantProdFlat J₀ m T (β_of α_u α_v β ∘ krewIdx T) -
           cumulantProdFlatCent hl hJ₀ T (β_of α_u α_v β ∘ krewIdx T)) *
          iterContractOpM0 hl hJ₀ hJ τ b r β Fy n) ≤
          (J₀ : ℝ)⁻¹ ^ r *
            ‖cumulantProdFlat J₀ m T (β_of α_u α_v β ∘ krewIdx T) -
             cumulantProdFlatCent hl hJ₀ T (β_of α_u α_v β ∘ krewIdx T)‖ *
            (B_M0 ^ r * (hs1AlgConst lam s) ^ (k + 1) * hsKNorm s F) := fun β => by
      have hm := iterContractOpM0_bound hl hs hJ₀ hJ hBM0 hopM0 r 2 β hFy.1
      have hsm := hsK_smul s ((((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) *
        (cumulantProdFlat J₀ m T (β_of α_u α_v β ∘ krewIdx T) -
         cumulantProdFlatCent hl hJ₀ T (β_of α_u α_v β ∘ krewIdx T))) hm.1
      refine ⟨hsm.1, ?_⟩
      rw [hsm.2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hm.2.1.trans ((mul_le_mul_of_nonneg_left hFy.2 (pow_nonneg hBM0 r)).trans_eq (by ring))) (by positivity)
    have hsum := hsK_finset_sum (Finset.univ : Finset (Fin r → Fin J₀)) s _ fun β _ => (hterm β).1
    refine ⟨hsum.1, hsum.2.trans ?_⟩
    have hle1 : (∑ β : Fin r → Fin J₀, hsKNorm s (fun n =>
          (((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) *
            (cumulantProdFlat J₀ m T (β_of α_u α_v β ∘ krewIdx T) -
             cumulantProdFlatCent hl hJ₀ T (β_of α_u α_v β ∘ krewIdx T)) *
            iterContractOpM0 hl hJ₀ hJ τ b r β Fy n)) ≤
        ((J₀ : ℝ)⁻¹ ^ r * ∑ β : Fin r → Fin J₀,
          ‖cumulantProdFlat J₀ m T (β_of α_u α_v β ∘ krewIdx T) -
           cumulantProdFlatCent hl hJ₀ T (β_of α_u α_v β ∘ krewIdx T)‖) *
        (B_M0 ^ r * (hs1AlgConst lam s) ^ (k + 1) * hsKNorm s F) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun β _ => (hterm β).2.trans_eq (by ring)
    -- Reindex `∑ β : Fin r → Fin J₀` to `Finset.univ.filter (β c₀ = α_u ∧ β c₁ = α_v)`!
    have hbij : (∑ β : Fin r → Fin J₀,
          ‖cumulantProdFlat J₀ m T (β_of α_u α_v β ∘ krewIdx T) -
           cumulantProdFlatCent hl hJ₀ T (β_of α_u α_v β ∘ krewIdx T)‖) =
        ∑ β' ∈ Finset.univ.filter (fun β' : Fin K → Fin J₀ => β' c₀ = α_u ∧ β' c₁ = α_v),
          ‖cumulantProdFlat J₀ m T (β' ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β' ∘ krewIdx T)‖ := by
      refine Finset.sum_bij (fun β _ => β_of α_u α_v β) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro β _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [β_of]
          have h0 : eT.symm c₀ = ⟨r, by omega⟩ := by
            apply eT.injective; rw [Equiv.apply_symm_apply]; exact (twoPinEquiv_c0 c₀ c₁ hne).symm
          rw [h0]; simp
        · dsimp only [β_of]
          have h1 : eT.symm c₁ = ⟨r + 1, by omega⟩ := by
            apply eT.injective; rw [Equiv.apply_symm_apply]; exact (twoPinEquiv_c1 c₀ c₁ hne).symm
          rw [h1]; simp
      · intro β₁ _ β₂ _ heq; funext q
        have hq := congrFun heq (eT ⟨q.val, by omega⟩)
        simpa [β_of, q.isLt] using hq
      · intro β' hβ'
        rw [Finset.mem_filter] at hβ'
        refine ⟨fun q => β' (eT ⟨q.val, by omega⟩), Finset.mem_univ _, funext fun c => ?_⟩
        dsimp only [β_of]
        by_cases hlt : (eT.symm c).val < r
        · rw [dif_pos hlt]; congr 1; exact Equiv.apply_symm_apply eT c
        · rw [dif_neg hlt]
          by_cases heq0 : (eT.symm c).val = r
          · rw [if_pos heq0]
            have hc0 : c = c₀ := by
              have : eT.symm c = ⟨r, by omega⟩ := Fin.ext heq0
              rw [← Equiv.apply_symm_apply eT c, this]; exact twoPinEquiv_c0 c₀ c₁ hne
            rw [hc0, hβ'.2.1]
          · rw [if_neg heq0]
            have hc1 : c = c₁ := by
              have hlt' : (eT.symm c).val < r + 2 := (eT.symm c).isLt
              have : eT.symm c = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [← Equiv.apply_symm_apply eT c, this]; exact twoPinEquiv_c1 c₀ c₁ hne
            rw [hc1, hβ'.2.2]
    have h2p := (hkrew_bd hJ₀ m hm1 hdisc_le1 hk T).2.2 c₁ hne.symm α_u α_v
    refine hle1.trans ?_
    rw [hbij]
    calc _ ≤ (C_krew * (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2)) *
          (B_M0 ^ r * (hs1AlgConst lam s) ^ (k + 1) * hsKNorm s F) :=
        mul_le_mul_of_nonneg_right h2p (by have := hs1AlgConst_pos hl s; have := hsKNorm_nonneg s F; positivity)
      _ = C_err * B_M0 ^ r * (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2) * hsKNorm s F := by
        dsimp only [C_err]; ring
  · -- Exact evaluation identity for `u ≠ v`:
    intro u v _huv
    have hp_pos : ∀ z, 0 < p z := fun z => wtPM_pos_pos hl hJ₀ hJ (by linarith) hb z
    -- Collapse `xs` (with `xs 0 = u ∧ xs i₁ = v`) to `us : Fin r → Fin J₀ × Fin J` via `eT`!
    let zs_of (us : Fin r → Fin J₀ × Fin J) : Fin K → Fin J₀ × Fin J := fun c =>
      let idx := eT.symm c
      if hlt : idx.val < r then us ⟨idx.val, hlt⟩
      else if idx.val = r then u else v
    have hzs_c0 : ∀ us, zs_of us c₀ = u := fun us => by
      dsimp only [zs_of]
      have h0 : eT.symm c₀ = ⟨r, by omega⟩ := by
        apply eT.injective; rw [Equiv.apply_symm_apply]; exact (twoPinEquiv_c0 c₀ c₁ hne).symm
      rw [h0]; simp
    have hzs_c1 : ∀ us, zs_of us c₁ = v := fun us => by
      dsimp only [zs_of]
      have h1 : eT.symm c₁ = ⟨r + 1, by omega⟩ := by
        apply eT.injective; rw [Equiv.apply_symm_apply]; exact (twoPinEquiv_c1 c₀ c₁ hne).symm
      rw [h1]; simp
    have hprod_zs : ∀ us : Fin r → Fin J₀ × Fin J,
        (((p u * p v : ℝ) : ℂ))⁻¹ * (∏ c : Fin K, ((p (zs_of us c) : ℝ) : ℂ)) =
          ∏ q : Fin r, ((p (us q) : ℝ) : ℂ) := fun us => by
      rw [← eT.prod_comp]
      have hsplit : (∏ idx : Fin (r + 2), ((p (zs_of us (eT idx)) : ℝ) : ℂ)) =
          (∏ q : Fin r, ((p (us q) : ℝ) : ℂ)) * (((p u : ℝ) : ℂ) * ((p v : ℝ) : ℂ)) := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hlast1 : eT (Fin.last (r + 1)) = c₁ := twoPinEquiv_c1 c₀ c₁ hne
        have hlast0 : eT (Fin.last r).castSucc = c₀ := twoPinEquiv_c0 c₀ c₁ hne
        rw [hlast1, hlast0, hzs_c1, hzs_c0, mul_assoc]
        congr 1; refine Finset.prod_congr rfl fun q _ => ?_
        dsimp only [zs_of]; simp [q.isLt]
      rw [hsplit]
      have hpne : (((p u * p v : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos (hp_pos u) (hp_pos v)).ne'
      rw [← Complex.ofReal_mul, mul_comm (∏ q : Fin r, _), ← mul_assoc, inv_mul_cancel₀ hpne, one_mul]
    have hcollapse : (((p u * p v : ℝ) : ℂ))⁻¹ *
          ∑ xs ∈ Finset.univ.filter (fun xs : Fin (k + 1) → Fin J₀ × Fin J => xs 0 = u ∧ xs i₁ = v),
            hsKEval lam F (fun j => newCellRep hl hJ (xs j).2) *
            cumulantProdFlat J₀ m T (fun j => (xs j).1) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod =
        ∑ us : Fin r → Fin J₀ × Fin J,
          (∏ q : Fin r, ((p (us q) : ℝ) : ℂ)) *
          hsKEval lam F (fun j => newCellRep hl hJ (zs_of us (krewIdx T j)).2) *
          cumulantProdFlat J₀ m T (fun j => (zs_of us (krewIdx T j)).1) := by
      let Sgood := (Finset.univ.filter (fun xs : Fin (k + 1) → Fin J₀ × Fin J => xs 0 = u ∧ xs i₁ = v)).filter
        (fun xs => ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod ≠ 0)
      rw [← Finset.sum_subset (s₁ := Sgood) (Finset.filter_subset _ _)]
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun xs _ => fun q : Fin r => xs (krewRep T (eT ⟨q.val, by omega⟩))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro xs₁ h1 xs₂ h2 heq
          have hc1 := eq_comp_krewIdx_of_krewerasWeight_ne_zero (Finset.mem_filter.mp h1).2
          have hc2 := eq_comp_krewIdx_of_krewerasWeight_ne_zero (Finset.mem_filter.mp h2).2
          have hf1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hf2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hrep : ∀ c : Fin K, xs₁ (krewRep T c) = xs₂ (krewRep T c) := fun c => by
            by_cases hlt : (eT.symm c).val < r
            · have hq := congrFun heq ⟨(eT.symm c).val, hlt⟩
              dsimp only at hq
              have he : eT ⟨(eT.symm c).val, by omega⟩ = c := Equiv.apply_symm_apply eT c
              rwa [he] at hq
            · by_cases he0 : (eT.symm c).val = r
              · have hc0' : c = c₀ := by
                  rw [← Equiv.apply_symm_apply eT c, show eT.symm c = ⟨r, by omega⟩ from Fin.ext he0]; exact twoPinEquiv_c0 c₀ c₁ hne
                subst hc0'
                have hx1 := congrFun hc1 0; simp only [Function.comp_apply] at hx1
                have hx2 := congrFun hc2 0; simp only [Function.comp_apply] at hx2
                rw [← hx1, ← hx2, hf1.1, hf2.1]
              · have hc1' : c = c₁ := by
                  have hlt' : (eT.symm c).val < r + 2 := (eT.symm c).isLt
                  rw [← Equiv.apply_symm_apply eT c, show eT.symm c = ⟨r + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact twoPinEquiv_c1 c₀ c₁ hne
                subst hc1'
                have hx1 := congrFun hc1 i₁; simp only [Function.comp_apply] at hx1
                have hx2 := congrFun hc2 i₁; simp only [Function.comp_apply] at hx2
                rw [← hx1, ← hx2, hf1.2, hf2.2]
          rw [hc1, hc2]; funext j; exact hrep (krewIdx T j)
        · intro us _
          refine ⟨zs_of us ∘ krewIdx T, ?_, funext fun q => by
            simp only [Function.comp_apply, krewIdx_krewRep, zs_of, Equiv.symm_apply_apply, q.isLt, ↓reduceDIte]⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, hzs_c0 us, hzs_c1 us⟩, ?_⟩
          rw [krewerasWeight_prod_comp_krewIdx p T (zs_of us)]
          exact Finset.prod_ne_zero_iff.mpr fun c _ => by exact_mod_cast (hp_pos _).ne'
        · intro xs hxs
          have hnz := (Finset.mem_filter.mp hxs).2
          have hfl := (Finset.mem_filter.mp (Finset.mem_filter.mp hxs).1).2
          have hcomp := eq_comp_krewIdx_of_krewerasWeight_ne_zero hnz
          have heq_zs : xs = zs_of (fun q => xs (krewRep T (eT ⟨q.val, by omega⟩))) ∘ krewIdx T := by
            conv_lhs => rw [hcomp]
            congr 1; funext c; dsimp only [zs_of]
            by_cases hlt : (eT.symm c).val < r
            · rw [dif_pos hlt]; congr 2; exact (Equiv.apply_symm_apply eT c).symm
            · rw [dif_neg hlt]
              by_cases he0 : (eT.symm c).val = r
              · rw [if_pos he0]
                have hc0' : c = c₀ := by
                  rw [← Equiv.apply_symm_apply eT c, show eT.symm c = ⟨r, by omega⟩ from Fin.ext he0]; exact twoPinEquiv_c0 c₀ c₁ hne
                subst hc0'
                have hx0 := congrFun hcomp 0; simp only [Function.comp_apply] at hx0; rw [← hx0, hfl.1]
              · rw [if_neg he0]
                have hc1' : c = c₁ := by
                  have hlt' : (eT.symm c).val < r + 2 := (eT.symm c).isLt
                  rw [← Equiv.apply_symm_apply eT c, show eT.symm c = ⟨r + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact twoPinEquiv_c1 c₀ c₁ hne
                subst hc1'
                have hx1 := congrFun hcomp i₁; simp only [Function.comp_apply] at hx1; rw [← hx1, hfl.2]
          conv_lhs => rw [heq_zs, krewerasWeight_prod_comp_krewIdx p T _]
          have hp := hprod_zs (fun q => xs (krewRep T (eT ⟨q.val, by omega⟩)))
          calc (((p u * p v : ℝ) : ℂ))⁻¹ * (hsKEval lam F _ * cumulantProdFlat J₀ m T _ * ∏ c : Fin K, _)
              = ((((p u * p v : ℝ) : ℂ))⁻¹ * ∏ c : Fin K, _) * hsKEval lam F _ * cumulantProdFlat J₀ m T _ := by ring
            _ = (∏ q : Fin r, ((p (xs (krewRep T (eT ⟨q.val, by omega⟩))) : ℝ) : ℂ)) *
                  hsKEval lam F _ * cumulantProdFlat J₀ m T _ := by rw [hp]; rfl
      · intro xs hxs hnot
        have hz : ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod = 0 := by
          by_contra hne0; exact hnot (Finset.mem_filter.mpr ⟨hxs, hne0⟩)
        rw [hz, mul_zero]
    rw [hcollapse]
    -- Evaluate `Main` at `![x_u, x_v, y_u, y_v]`:
    have hz4_mem : ∀ j : Fin 4,
        (![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ v.1, newCellRep hl hJ u.2, newCellRep hl hJ v.2] : Fin 4 → ℝ) j ∈
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> [exact coarseCentroid_mem hl hJ₀ _; exact coarseCentroid_mem hl hJ₀ _;
        exact newCellRep_mem hl hJ _; exact newCellRep_mem hl hJ _]
    have hMain_ev : hsKEval lam Main ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ v.1, newCellRep hl hJ u.2, newCellRep hl hJ v.2] =
        ∑ us : Fin r → Fin J₀ × Fin J,
          (∏ q : Fin r, ((p (us q) : ℝ) : ℂ)) *
          hsKEval lam F (fun j => newCellRep hl hJ (zs_of us (krewIdx T j)).2) *
          cumulantProdFlatCent hl hJ₀ T (fun j => (zs_of us (krewIdx T j)).1) := by
      rw [hMain.2.2 _ hz4_mem]
      refine Finset.sum_congr rfl fun us _ => ?_
      let arg : Fin (2 * r + 4) → ℝ := fun idx =>
        if hlt : idx.val < 2 * r then
          if idx.val % 2 = 0 then coarseCentroid hl hJ₀ (us ⟨idx.val / 2, by omega⟩).1
          else newCellRep hl hJ (us ⟨idx.val / 2, by omega⟩).2
        else (![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ v.1, newCellRep hl hJ u.2, newCellRep hl hJ v.2] : Fin 4 → ℝ)
          ⟨idx.val - 2 * r, by omega⟩
      have harg_mem : ∀ idx, arg idx ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun idx => by
        dsimp only [arg]; split_ifs
        · exact coarseCentroid_mem hl hJ₀ _
        · exact newCellRep_mem hl hJ _
        · exact hz4_mem _
      have harg_x : (fun c => arg (φ_x c)) = fun c => coarseCentroid hl hJ₀ (zs_of us c).1 := funext fun c => by
        dsimp only [arg, φ_x, zs_of]
        by_cases hlt : (eT.symm c).val < r
        · rw [dif_pos hlt, dif_pos hlt]
          simp only [Fin.val_mk]
          rw [dif_pos (by omega), if_pos (by omega)]
          congr 3; apply Fin.ext; dsimp only; omega
        · rw [dif_neg hlt, dif_neg hlt]
          by_cases he0 : (eT.symm c).val = r
          · rw [if_pos he0, if_pos he0]
            simp only [Fin.val_mk]
            rw [dif_neg (by omega)]
            have : (⟨2 * r - 2 * r, by omega⟩ : Fin 4) = 0 := Fin.ext (by simp)
            rw [this]; rfl
          · rw [if_neg he0, if_neg he0]
            simp only [Fin.val_mk]
            rw [dif_neg (by omega)]
            have : (⟨2 * r + 1 - 2 * r, by omega⟩ : Fin 4) = 1 := Fin.ext (by simp)
            rw [this]; rfl
      have harg_y : (fun j => arg (φ_y j)) = fun j => newCellRep hl hJ (zs_of us (krewIdx T j)).2 := funext fun j => by
        dsimp only [arg, φ_y, zs_of]
        by_cases hlt : (eT.symm (krewIdx T j)).val < r
        · rw [dif_pos hlt, dif_pos hlt]
          simp only [Fin.val_mk]
          rw [dif_pos (by omega), if_neg (by omega)]
          congr 3; apply Fin.ext; dsimp only; omega
        · rw [dif_neg hlt, dif_neg hlt]
          by_cases he0 : (eT.symm (krewIdx T j)).val = r
          · rw [if_pos he0, if_pos he0]
            simp only [Fin.val_mk]
            rw [dif_neg (by omega)]
            have : (⟨2 * r + 2 - 2 * r, by omega⟩ : Fin 4) = 2 := Fin.ext (by simp)
            rw [this]; rfl
          · rw [if_neg he0, if_neg he0]
            simp only [Fin.val_mk]
            rw [dif_neg (by omega)]
            have : (⟨2 * r + 3 - 2 * r, by omega⟩ : Fin 4) = 3 := Fin.ext (by simp)
            rw [this]; rfl
      change (∏ q : Fin r, ((p (us q) : ℝ) : ℂ)) * hsKEval lam G_comb arg = _
      rw [hsKEval_mul hl hs hPx.1 hPy.1 harg_mem, hsKEval_pullback hl hs φ_x hCT_is harg_mem,
        hsKEval_pullback hl hs φ_y hF harg_mem, harg_x, harg_y, hCT_ev hJ₀ (fun c => (zs_of us c).1)]
      dsimp only [Function.comp_def]; ring
    -- Evaluate `Err u.1 v.1` at `![y_u, y_v]`:
    have hz2_mem : ∀ j : Fin 2, (![newCellRep hl hJ u.2, newCellRep hl hJ v.2] : Fin 2 → ℝ) j ∈
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> exact newCellRep_mem hl hJ _
    have hErr_ev : hsKEval lam (Err u.1 v.1) ![newCellRep hl hJ u.2, newCellRep hl hJ v.2] =
        ∑ us : Fin r → Fin J₀ × Fin J,
          (∏ q : Fin r, ((p (us q) : ℝ) : ℂ)) *
          hsKEval lam F (fun j => newCellRep hl hJ (zs_of us (krewIdx T j)).2) *
          (cumulantProdFlat J₀ m T (fun j => (zs_of us (krewIdx T j)).1) -
           cumulantProdFlatCent hl hJ₀ T (fun j => (zs_of us (krewIdx T j)).1)) := by
      have hterm_is : ∀ β : Fin r → Fin J₀, IsHsK s (fun n => (((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) *
          (cumulantProdFlat J₀ m T (β_of u.1 v.1 β ∘ krewIdx T) -
           cumulantProdFlatCent hl hJ₀ T (β_of u.1 v.1 β ∘ krewIdx T)) *
          iterContractOpM0 hl hJ₀ hJ τ b r β Fy n) := fun β =>
        (hsK_smul s _ (iterContractOpM0_bound hl hs hJ₀ hJ hBM0 hopM0 r 2 β hFy.1).1).1
      rw [hsKEval_finset_sum Finset.univ hl (by omega) _ (fun β _ => hterm_is β) hz2_mem]
      -- Split `us : Fin r → Fin J₀ × Fin J` into `(β : Fin r → Fin J₀, as : Fin r → Fin J)`!
      let eProd : (Fin r → Fin J₀) × (Fin r → Fin J) ≃ (Fin r → Fin J₀ × Fin J) :=
        { toFun := fun ⟨β, as⟩ q => (β q, as q)
          invFun := fun us => (fun q => (us q).1, fun q => (us q).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      rw [← eProd.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hm := iterContractOpM0_bound hl hs hJ₀ hJ hBM0 hopM0 r 2 β hFy.1
      rw [hsKEval_smul, hm.2.2 _ hz2_mem, Finset.mul_sum]
      refine Finset.sum_congr rfl fun as _ => ?_
      let arg2 : Fin (r + 2) → ℝ := fun idx =>
        if hlt : idx.val < r then newCellRep hl hJ (as ⟨idx.val, hlt⟩)
        else (![newCellRep hl hJ u.2, newCellRep hl hJ v.2] : Fin 2 → ℝ) ⟨idx.val - r, by omega⟩
      have harg2_mem : ∀ idx, arg2 idx ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun idx => by
        dsimp only [arg2]; split_ifs; exact newCellRep_mem hl hJ _; exact hz2_mem _
      have harg2_y : (fun j => arg2 (ψ_y j)) = fun j => newCellRep hl hJ (zs_of (eProd (β, as)) (krewIdx T j)).2 :=
        funext fun j => by
          dsimp only [arg2, ψ_y, zs_of, eProd, Equiv.coe_fn_mk]
          by_cases hlt : (eT.symm (krewIdx T j)).val < r
          · rw [dif_pos hlt, dif_pos hlt, dif_pos hlt]
          · rw [dif_neg hlt, dif_neg hlt]
            by_cases he0 : (eT.symm (krewIdx T j)).val = r
            · rw [if_pos he0, if_pos he0]; simp only [Fin.val_mk]; rw [dif_neg (by omega)]
              have : (⟨r - r, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp)
              simp [this]
            · rw [if_neg he0, if_neg he0]; simp only [Fin.val_mk]; rw [dif_neg (by omega)]
              have : (⟨r + 1 - r, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
              simp [this]
      have hβ_eq : (fun j => (zs_of (eProd (β, as)) (krewIdx T j)).1) = β_of u.1 v.1 β ∘ krewIdx T :=
        funext fun j => by
          dsimp only [zs_of, β_of, eProd, Equiv.coe_fn_mk, Function.comp_apply]
          split_ifs <;> rfl
      have hJ_cancel : (((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) *
          (∏ q : Fin r, (((J₀ : ℝ) * p (β q, as q) : ℝ) : ℂ)) =
          ∏ q : Fin r, ((p (eProd (β, as) q) : ℝ) : ℂ) := by
        have h1 : (∏ q : Fin r, (((J₀ : ℝ) * p (β q, as q) : ℝ) : ℂ)) =
            (((J₀ : ℝ) ^ r : ℝ) : ℂ) * ∏ q : Fin r, ((p (β q, as q) : ℝ) : ℂ) := by
          simp_rw [Complex.ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Complex.ofReal_pow]
        rw [h1, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ hJ₀p.ne', one_pow, Complex.ofReal_one, one_mul]
        rfl
      rw [hsKEval_pullback hl hs ψ_y hF harg2_mem, harg2_y, hβ_eq]
      calc (((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) * (cumulantProdFlat J₀ m T _ - cumulantProdFlatCent hl hJ₀ T _) *
            ((∏ q : Fin r, (((J₀ : ℝ) * p (β q, as q) : ℝ) : ℂ)) * hsKEval lam F _)
          = ((((J₀ : ℝ)⁻¹ ^ r : ℝ) : ℂ) * ∏ q : Fin r, (((J₀ : ℝ) * p (β q, as q) : ℝ) : ℂ)) *
            hsKEval lam F _ * (cumulantProdFlat J₀ m T _ - cumulantProdFlatCent hl hJ₀ T _) := by ring
        _ = _ := by rw [hJ_cancel]
    rw [hMain_ev, hErr_ev, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun us _ => by ring

private theorem flatA_hsK_decomp {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ (CA_nat CA_err : ℝ), 0 ≤ CA_nat ∧ 0 ≤ CA_err ∧
      ∀ {J₀ J h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
        1 ≤ τ → 0 < b → τ * b ≤ 1 →
        ∀ (m : List (Fin J₀) → ℂ)
          (_hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
          (_hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
          {B_N0 B_M0 : ℝ} (_hBN0_nn : 0 ≤ B_N0) (_hBN0_le : B_N0 ≤ hs1AlgConst lam s + 1)
          (_hBM0_nn : 0 ≤ B_M0)
          (_hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
            hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G)
          (_hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
            hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f)
          (η : HsHead s h),
        let p := wtPM_pos hl hJ₀ hJ τ b
        let ε₂ : ℝ := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
        ∃ (Anat : (Fin 4 → ℕ) → ℂ) (Aerr : Fin J₀ → Fin J₀ → (Fin 2 → ℕ) → ℂ),
          IsHsK s Anat ∧ hsKNorm s Anat ≤ CA_nat * ‖η‖ ∧
          (∀ α_u α_v, IsHsK s (Aerr α_u α_v) ∧ hsKNorm s (Aerr α_u α_v) ≤ CA_err * (1 + B_M0) ^ 4 * ε₂ * ‖η‖) ∧
          (∀ u w : Fin J₀ × Fin J, u ≠ w →
            flatA hl (s := s) (h := h) hJ p m u w η =
              hsKEval lam Anat ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] +
              hsKEval lam (Aerr u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]) := by
  have hs2 : 2 ≤ s := by omega
  obtain ⟨C_dress, hCd_pos, hdress⟩ := dressedHead4HsK_spec hl hs
  have hdec4 : ∀ T : RootedCactus 4, ¬ SameKreweras T 0 (3 : Fin 4) →
      ∃ C_m C_e : ℝ, 0 < C_m ∧ 0 < C_e ∧ _ := fun T hns =>
    twoPinnedCactus_decomp hl hs (k := 3) (by omega) (3 : Fin 4) T hns
  choose Cm4 Ce4 hCm4_pos hCe4_pos hT4 using hdec4
  let BNmax : ℝ := hs1AlgConst lam s + 1
  have hBNmax1 : 1 ≤ BNmax := by dsimp only [BNmax]; linarith [hs1AlgConst_pos hl s]
  let CA_nat : ℝ := 4 * C_dress * BNmax ^ 2 * ∑ T : RootedCactus 4, if hns : ¬ SameKreweras T 0 (3 : Fin 4) then Cm4 T hns else 0
  let CA_err : ℝ := 4 * C_dress * ∑ T : RootedCactus 4, if hns : ¬ SameKreweras T 0 (3 : Fin 4) then Ce4 T hns else 0
  have hCAn_nn : 0 ≤ CA_nat := mul_nonneg (by positivity) (Finset.sum_nonneg fun T _ => by
    by_cases h : ¬ SameKreweras T 0 (3 : Fin 4)
    · rw [dif_pos h]; exact (hCm4_pos T h).le
    · rw [dif_neg h])
  have hCAe_nn : 0 ≤ CA_err := mul_nonneg (by positivity) (Finset.sum_nonneg fun T _ => by
    by_cases h : ¬ SameKreweras T 0 (3 : Fin 4)
    · rw [dif_pos h]; exact (hCe4_pos T h).le
    · rw [dif_neg h])
  refine ⟨CA_nat, CA_err, hCAn_nn, hCAe_nn,
    fun {J₀ J h} hJ₀ hJ {τ b} hτ hb hθ1 m hm1 hdisc_le1 {B_N0 B_M0} hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 η => ?_⟩
  let p := wtPM_pos hl hJ₀ hJ τ b
  let ε₂ : ℝ := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
  have hε₂_nn : 0 ≤ ε₂ := add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (by positivity)
  have hBM1 : 1 ≤ 1 + B_M0 := by linarith
  have hBM_le : ∀ r ≤ 4, B_M0 ^ r ≤ (1 + B_M0) ^ 4 := fun r hr =>
    (pow_le_pow_left₀ hBM0_nn (by linarith : B_M0 ≤ 1 + B_M0) r).trans (pow_le_pow_right₀ hBM1 hr)
  have hBN_le2 : ∀ r ≤ 2, B_N0 ^ r ≤ BNmax ^ 2 := fun r hr =>
    (pow_le_pow_left₀ hBN0_nn hBN0_le r).trans (pow_le_pow_right₀ hBNmax1 hr)
  have hp_pos : ∀ z, 0 < p z := fun z => wtPM_pos_pos hl hJ₀ hJ (by linarith) hb z
  have hFη := hdress η.toSub.val
  have hper : ∀ T : RootedCactus 4, ∃ (Mt : (Fin 4 → ℕ) → ℂ) (Et : Fin J₀ → Fin J₀ → (Fin 2 → ℕ) → ℂ),
      IsHsK s Mt ∧ hsKNorm s Mt ≤ (if hns : ¬ SameKreweras T 0 (3 : Fin 4) then Cm4 T hns else 0) * BNmax ^ 2 * (C_dress * ‖η‖) ∧
      (∀ α_u α_v, IsHsK s (Et α_u α_v) ∧ hsKNorm s (Et α_u α_v) ≤
        (if hns : ¬ SameKreweras T 0 (3 : Fin 4) then Ce4 T hns else 0) * (1 + B_M0) ^ 4 * ε₂ * (C_dress * ‖η‖)) ∧
      (∀ u w : Fin J₀ × Fin J, u ≠ w →
        (((p u * p w : ℝ) : ℂ))⁻¹ *
          ∑ a, ∑ b', cellDressedTensor hl hJ η.toSub.val u a b' w *
            cumulantProdFlat J₀ m T (fun j => (![u, a, b', w] j).1) *
            ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![u, a, b', w] B).prod =
          hsKEval lam Mt ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] +
          hsKEval lam (Et u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]) := fun T => by
    by_cases hns : ¬ SameKreweras T 0 (3 : Fin 4)
    · obtain ⟨Mt, Et, hMt_is, hMt_bd, hEt_bd, hEv⟩ :=
        hT4 T hns hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBM0_nn hopN0 hopM0 hFη.1
      have hrle : krewLen T - 2 ≤ 2 := by have := krewLen_le T; omega
      refine ⟨Mt, Et, hMt_is, ?_, fun α_u α_v => ⟨(hEt_bd α_u α_v).1, ?_⟩, fun u w huw => ?_⟩
      · rw [dif_pos hns]
        calc hsKNorm s Mt ≤ Cm4 T hns * B_N0 ^ (krewLen T - 2) * hsKNorm s (dressedHead4HsK hl η.toSub.val) := hMt_bd
          _ ≤ Cm4 T hns * BNmax ^ 2 * (C_dress * ‖η‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hBN_le2 _ hrle) (hCm4_pos T hns).le) hFη.2.1 (hsKNorm_nonneg s _) (by have := (hCm4_pos T hns).le; positivity)
      · rw [dif_pos hns]
        calc hsKNorm s (Et α_u α_v) ≤ Ce4 T hns * B_M0 ^ (krewLen T - 2) * ε₂ * hsKNorm s (dressedHead4HsK hl η.toSub.val) := (hEt_bd α_u α_v).2
          _ ≤ Ce4 T hns * (1 + B_M0) ^ 4 * ε₂ * (C_dress * ‖η‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBM_le _ (by omega)) (hCe4_pos T hns).le) hε₂_nn)
                hFη.2.1 (hsKNorm_nonneg s _) (by have := (hCe4_pos T hns).le; positivity)
      · rw [← hEv u w huw]; congr 1
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_bij (fun ab _ => ![u, ab.1, ab.2, w]) ?_ ?_ ?_ ?_
        · intro ab _; simp
        · intro a1 _ a2 _ heq
          exact Prod.ext (by simpa using congrFun heq (1 : Fin 4)) (by simpa using congrFun heq (2 : Fin 4))
        · intro xs hxs; rw [Finset.mem_filter] at hxs
          refine ⟨(xs 1, xs 2), Finset.mem_univ _, funext fun j => ?_⟩
          fin_cases j <;> simp [hxs.2.1, hxs.2.2]
        · intro ab _; congr 2; exact (hFη.2.2 hJ u ab.1 ab.2 w).symm
    · push_neg at hns
      refine ⟨fun _ => 0, fun _ _ _ => 0, hsK_zero s 4, by rw [dif_neg (not_not.mpr hns), hsKNorm_fun_zero s 4]; simp,
        fun _ _ => ⟨hsK_zero s 2, by rw [dif_neg (not_not.mpr hns), hsKNorm_fun_zero s 2]; simp⟩, fun u w huw => ?_⟩
      simp only [hsKEval_fun_zero, add_zero]
      have hz : ∀ a b', ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![u, a, b', w] B).prod = 0 := fun a b' =>
        krewerasWeight_prod_eq_zero_of_same_ne p T ![u, a, b', w] hns huw
      simp [hz]
  choose Mt Et hMt_is hMt_bd hEt hEv using hper
  let Anat : (Fin 4 → ℕ) → ℂ := fun n => 4 * ∑ T : RootedCactus 4, Mt T n
  let Aerr (α_u α_v : Fin J₀) : (Fin 2 → ℕ) → ℂ := fun n => 4 * ∑ T : RootedCactus 4, Et T α_u α_v n
  have hsm_n := hsK_smul s (4 : ℂ) (hsK_finset_sum Finset.univ s Mt fun T _ => hMt_is T).1
  refine ⟨Anat, Aerr, hsm_n.1, ?_, fun α_u α_v => ?_, fun u w huw => ?_⟩
  · rw [hsm_n.2, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((hsK_finset_sum Finset.univ s Mt fun T _ => hMt_is T).2.trans
      (Finset.sum_le_sum fun T _ => hMt_bd T)) (by norm_num)).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]; dsimp only [CA_nat]; ring
  · have hsm_e := hsK_smul s (4 : ℂ) (hsK_finset_sum Finset.univ s (fun T => Et T α_u α_v) fun T _ => (hEt T α_u α_v).1).1
    refine ⟨hsm_e.1, ?_⟩
    rw [hsm_e.2, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((hsK_finset_sum Finset.univ s _ fun T _ => (hEt T α_u α_v).1).2.trans
      (Finset.sum_le_sum fun T _ => (hEt T α_u α_v).2)) (by norm_num)).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; dsimp only [CA_err]; ring
  · unfold flatA; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [if_pos ⟨huw, hp_pos u, hp_pos w⟩]
    have hz4 : ∀ j : Fin 4, (![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] : Fin 4 → ℝ) j ∈
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> [exact coarseCentroid_mem hl hJ₀ _; exact coarseCentroid_mem hl hJ₀ _;
        exact newCellRep_mem hl hJ _; exact newCellRep_mem hl hJ _]
    have hz2 : ∀ j : Fin 2, (![newCellRep hl hJ u.2, newCellRep hl hJ w.2] : Fin 2 → ℝ) j ∈
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> exact newCellRep_mem hl hJ _
    dsimp only [Anat, Aerr]
    rw [hsKEval_smul, hsKEval_smul, hsKEval_finset_sum Finset.univ hl hs2 Mt (fun T _ => hMt_is T) hz4,
      hsKEval_finset_sum Finset.univ hl hs2 (fun T => Et T u.1 w.1) (fun T _ => (hEt T u.1 w.1).1) hz2,
      ← mul_add, ← Finset.sum_add_distrib]
    have hrew : (∑ T : RootedCactus 4,
        (hsKEval lam (Mt T) ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] +
         hsKEval lam (Et T u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2])) =
        (((p u * p w : ℝ) : ℂ))⁻¹ * ∑ a, ∑ b', cellDressedTensor hl hJ η.toSub.val u a b' w *
          geodesicWordMeanFlatProb p m ![u, a, b', w] := by
      simp_rw [← hEv _ u w huw, ← Finset.mul_sum]
      congr 1; unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred
      simp only [↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun T _ => by ring
    rw [hrew]; ring

private theorem flatGammaSymm_hsK_decomp {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ (CG_nat CG_err : ℝ), 0 ≤ CG_nat ∧ 0 ≤ CG_err ∧
      ∀ {J₀ J h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
        1 ≤ τ → 0 < b → τ * b ≤ 1 →
        ∀ (m : List (Fin J₀) → ℂ)
          (_hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
          (_hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
          {B_N0 B_M0 : ℝ} (_hBN0_nn : 0 ≤ B_N0) (_hBN0_le : B_N0 ≤ hs1AlgConst lam s + 1)
          (_hBM0_nn : 0 ≤ B_M0)
          (_hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
            hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G)
          (_hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
            hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f)
          (χ η : HsHead s h),
        let p := wtPM_pos hl hJ₀ hJ τ b
        let ε₂ : ℝ := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
        ∃ (Gnat : (Fin 4 → ℕ) → ℂ) (Gerr : Fin J₀ → Fin J₀ → (Fin 2 → ℕ) → ℂ),
          IsHsK s Gnat ∧ hsKNorm s Gnat ≤ CG_nat * ‖χ‖ * ‖η‖ ∧
          (∀ xs : Fin 4 → ℝ, (∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) → (hsKEval lam Gnat xs).im = 0) ∧
          (∀ α_u α_v, IsHsK s (Gerr α_u α_v) ∧ hsKNorm s (Gerr α_u α_v) ≤ CG_err * (1 + B_M0) ^ 4 * ε₂ * ‖χ‖ * ‖η‖) ∧
          (∀ u w : Fin J₀ × Fin J, u ≠ w →
            ((flatGammaSymm hl (s := s) (h := h) hJ p m u w χ η : ℝ) : ℂ) =
              hsKEval lam Gnat ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] +
              hsKEval lam (Gerr u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]) := by
  have hs2 : 2 ≤ s := by omega
  obtain ⟨C_dress, hCd_pos, hdress⟩ := dressedHead4HsK_spec hl hs
  have hdec6 : ∀ T : RootedCactus 6, ¬ SameKreweras T 0 (3 : Fin 6) →
      ∃ C_m C_e : ℝ, 0 < C_m ∧ 0 < C_e ∧ _ := fun T hns =>
    twoPinnedCactus_decomp hl hs (k := 5) (by omega) (3 : Fin 6) T hns
  choose Cm6 Ce6 hCm6_pos hCe6_pos hT6 using hdec6
  let BNmax : ℝ := hs1AlgConst lam s + 1
  have hBNmax1 : 1 ≤ BNmax := by dsimp only [BNmax]; linarith [hs1AlgConst_pos hl s]
  let C6_mul : ℝ := hsKAlgConst lam s 6 * (hs1AlgConst lam s) ^ 4 * (hs1AlgConst lam s) ^ 4 * C_dress ^ 2
  let CG_nat : ℝ := 16 * C6_mul * BNmax ^ 4 * ∑ T : RootedCactus 6, if hns : ¬ SameKreweras T 0 (3 : Fin 6) then Cm6 T hns else 0
  let CG_err : ℝ := 16 * C6_mul * ∑ T : RootedCactus 6, if hns : ¬ SameKreweras T 0 (3 : Fin 6) then Ce6 T hns else 0
  have hC6_pos : 0 < C6_mul := by
    have := hsKAlgConst_pos hl s 6; have := hs1AlgConst_pos hl s; dsimp only [C6_mul]; positivity
  have hCGn_nn : 0 ≤ CG_nat := mul_nonneg (by positivity) (Finset.sum_nonneg fun T _ => by
    by_cases h : ¬ SameKreweras T 0 (3 : Fin 6)
    · rw [dif_pos h]; exact (hCm6_pos T h).le
    · rw [dif_neg h])
  have hCGe_nn : 0 ≤ CG_err := mul_nonneg (by positivity) (Finset.sum_nonneg fun T _ => by
    by_cases h : ¬ SameKreweras T 0 (3 : Fin 6)
    · rw [dif_pos h]; exact (hCe6_pos T h).le
    · rw [dif_neg h])
  refine ⟨CG_nat, CG_err, hCGn_nn, hCGe_nn,
    fun {J₀ J h} hJ₀ hJ {τ b} hτ hb hθ1 m hm1 hdisc_le1 {B_N0 B_M0} hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 χ η => ?_⟩
  let p := wtPM_pos hl hJ₀ hJ τ b
  let ε₂ : ℝ := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
  have hε₂_nn : 0 ≤ ε₂ := add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (by positivity)
  have hBM1 : 1 ≤ 1 + B_M0 := by linarith
  have hBM_le : ∀ r ≤ 4, B_M0 ^ r ≤ (1 + B_M0) ^ 4 := fun r hr =>
    (pow_le_pow_left₀ hBM0_nn (by linarith : B_M0 ≤ 1 + B_M0) r).trans (pow_le_pow_right₀ hBM1 hr)
  have hBN_le4 : ∀ r ≤ 4, B_N0 ^ r ≤ BNmax ^ 4 := fun r hr =>
    (pow_le_pow_left₀ hBN0_nn hBN0_le r).trans (pow_le_pow_right₀ hBNmax1 hr)
  have hp_pos : ∀ z, 0 < p z := fun z => wtPM_pos_pos hl hJ₀ hJ (by linarith) hb z
  have hraw : ∀ (a₁ a₂ : HsHead s h),
      ∃ (Rnat : (Fin 4 → ℕ) → ℂ) (Rerr : Fin J₀ → Fin J₀ → (Fin 2 → ℕ) → ℂ),
        IsHsK s Rnat ∧ hsKNorm s Rnat ≤ CG_nat * ‖a₁‖ * ‖a₂‖ ∧
        (∀ α_u α_v, IsHsK s (Rerr α_u α_v) ∧ hsKNorm s (Rerr α_u α_v) ≤ CG_err * (1 + B_M0) ^ 4 * ε₂ * ‖a₁‖ * ‖a₂‖) ∧
        (∀ u w : Fin J₀ × Fin J, u ≠ w →
          flatGammaRaw hl hJ p m a₁.toSub.val a₂.toSub.val u w =
            hsKEval lam Rnat ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] +
            hsKEval lam (Rerr u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]) := fun a₁ a₂ => by
    have hd1 := hdress a₁.toSub.val; have hd2 := hdress a₂.toSub.val
    have hcj1 := hsK_conj s hd1.1
    have hp1 := hsK_pullback_bound hl hs (![0, 5, 4, 3] : Fin 4 → Fin 6) hcj1.1
    have hp2 := hsK_pullback_bound hl hs (![0, 1, 2, 3] : Fin 4 → Fin 6) hd2.1
    let F6 : (Fin 6 → ℕ) → ℂ := hsKMul hl (hsKPullback hl (![0, 5, 4, 3] : Fin 4 → Fin 6) (fun n => star (dressedHead4HsK hl a₁.toSub.val n)))
      (hsKPullback hl (![0, 1, 2, 3] : Fin 4 → Fin 6) (dressedHead4HsK hl a₂.toSub.val))
    have hF6 := hsK_mul hl hs hp1.1 hp2.1
    have hF6_norm : hsKNorm s F6 ≤ C6_mul * ‖a₁‖ * ‖a₂‖ := by
      calc hsKNorm s F6 ≤ hsKAlgConst lam s 6 * ((hs1AlgConst lam s) ^ 4 * (C_dress * ‖a₁‖)) * ((hs1AlgConst lam s) ^ 4 * (C_dress * ‖a₂‖)) :=
            hF6.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hp1.2.trans (by rw [hcj1.2]; exact mul_le_mul_of_nonneg_left hd1.2.1 (by have := hs1AlgConst_pos hl s; positivity))) (hsKAlgConst_pos hl s 6).le)
              (hp2.2.trans (mul_le_mul_of_nonneg_left hd2.2.1 (by have := hs1AlgConst_pos hl s; positivity))) (hsKNorm_nonneg s _) (by have := hsKAlgConst_pos hl s 6; have := hs1AlgConst_pos hl s; positivity))
        _ = C6_mul * ‖a₁‖ * ‖a₂‖ := by dsimp only [C6_mul]; ring
    have hF6_ev : ∀ u a b' w b2 a2 : Fin J₀ × Fin J,
        hsKEval lam F6 (fun j => newCellRep hl hJ ((![u, a, b', w, b2, a2] : Fin 6 → Fin J₀ × Fin J) j).2) =
          star (cellDressedTensor hl hJ a₁.toSub.val u a2 b2 w) * cellDressedTensor hl hJ a₂.toSub.val u a b' w := fun u a b' w b2 a2 => by
      have hys : ∀ j : Fin 6, newCellRep hl hJ ((![u, a, b', w, b2, a2] : Fin 6 → Fin J₀ × Fin J) j).2 ∈
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun _ => newCellRep_mem hl hJ _
      dsimp only [F6]
      rw [hsKEval_mul hl hs hp1.1 hp2.1 hys, hsKEval_pullback hl hs _ hcj1.1 hys, hsKEval_pullback hl hs _ hd2.1 hys,
        hsKEval_conj hl hs2 hd1.1 (fun j => hys _)]
      have h1 : (fun i : Fin 4 => newCellRep hl hJ ((![u, a, b', w, b2, a2] : Fin 6 → Fin J₀ × Fin J) ((![0, 5, 4, 3] : Fin 4 → Fin 6) i)).2) =
          ![newCellRep hl hJ u.2, newCellRep hl hJ a2.2, newCellRep hl hJ b2.2, newCellRep hl hJ w.2] := by
        funext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 4 => newCellRep hl hJ ((![u, a, b', w, b2, a2] : Fin 6 → Fin J₀ × Fin J) ((![0, 1, 2, 3] : Fin 4 → Fin 6) i)).2) =
          ![newCellRep hl hJ u.2, newCellRep hl hJ a.2, newCellRep hl hJ b'.2, newCellRep hl hJ w.2] := by
        funext i; fin_cases i <;> rfl
      rw [h1, h2, hd1.2.2 hJ u a2 b2 w, hd2.2.2 hJ u a b' w]
    have hper6 : ∀ T : RootedCactus 6, ∃ (Mt : (Fin 4 → ℕ) → ℂ) (Et : Fin J₀ → Fin J₀ → (Fin 2 → ℕ) → ℂ),
        IsHsK s Mt ∧ hsKNorm s Mt ≤ (if hns : ¬ SameKreweras T 0 (3 : Fin 6) then Cm6 T hns else 0) * BNmax ^ 4 * (C6_mul * ‖a₁‖ * ‖a₂‖) ∧
        (∀ α_u α_v, IsHsK s (Et α_u α_v) ∧ hsKNorm s (Et α_u α_v) ≤
          (if hns : ¬ SameKreweras T 0 (3 : Fin 6) then Ce6 T hns else 0) * (1 + B_M0) ^ 4 * ε₂ * (C6_mul * ‖a₁‖ * ‖a₂‖)) ∧
        (∀ u w : Fin J₀ × Fin J, u ≠ w →
          (((p u * p w : ℝ) : ℂ))⁻¹ *
            ∑ a, ∑ b', ∑ b2, ∑ a2, star (cellDressedTensor hl hJ a₁.toSub.val u a2 b2 w) *
              cellDressedTensor hl hJ a₂.toSub.val u a b' w *
              cumulantProdFlat J₀ m T (fun j => (![u, a, b', w, b2, a2] j).1) *
              ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![u, a, b', w, b2, a2] B).prod =
            hsKEval lam Mt ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] +
            hsKEval lam (Et u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]) := fun T => by
      by_cases hns : ¬ SameKreweras T 0 (3 : Fin 6)
      · obtain ⟨Mt, Et, hMt_is, hMt_bd, hEt_bd, hEv⟩ :=
          hT6 T hns hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBM0_nn hopN0 hopM0 hF6.1
        have hrle : krewLen T - 2 ≤ 4 := by have := krewLen_le T; omega
        refine ⟨Mt, Et, hMt_is, ?_, fun α_u α_v => ⟨(hEt_bd α_u α_v).1, ?_⟩, fun u w huw => ?_⟩
        · rw [dif_pos hns]
          calc hsKNorm s Mt ≤ Cm6 T hns * B_N0 ^ (krewLen T - 2) * hsKNorm s F6 := hMt_bd
            _ ≤ Cm6 T hns * BNmax ^ 4 * (C6_mul * ‖a₁‖ * ‖a₂‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hBN_le4 _ hrle) (hCm6_pos T hns).le) hF6_norm (hsKNorm_nonneg s _) (by have := (hCm6_pos T hns).le; positivity)
        · rw [dif_pos hns]
          calc hsKNorm s (Et α_u α_v) ≤ Ce6 T hns * B_M0 ^ (krewLen T - 2) * ε₂ * hsKNorm s F6 := (hEt_bd α_u α_v).2
            _ ≤ Ce6 T hns * (1 + B_M0) ^ 4 * ε₂ * (C6_mul * ‖a₁‖ * ‖a₂‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBM_le _ hrle) (hCe6_pos T hns).le) hε₂_nn)
                  hF6_norm (hsKNorm_nonneg s _) (by have := (hCe6_pos T hns).le; positivity)
        · rw [← hEv u w huw]; congr 1
          rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          refine Finset.sum_bij (fun q _ => ![u, q.1.1.1, q.1.1.2, w, q.1.2, q.2]) ?_ ?_ ?_ ?_
          · intro q _; simp
          · intro q1 _ q2 _ heq
            refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
            · simpa using congrFun heq (1 : Fin 6)
            · simpa using congrFun heq (2 : Fin 6)
            · simpa using congrFun heq (4 : Fin 6)
            · simpa using congrFun heq (5 : Fin 6)
          · intro xs hxs; rw [Finset.mem_filter] at hxs
            refine ⟨(((xs 1, xs 2), xs 4), xs 5), Finset.mem_univ _, funext fun j => ?_⟩
            fin_cases j <;> simp [hxs.2.1, hxs.2.2]
          · intro q _; congr 2; exact (hF6_ev u q.1.1.1 q.1.1.2 w q.1.2 q.2).symm
      · push_neg at hns
        refine ⟨fun _ => 0, fun _ _ _ => 0, hsK_zero s 4, by rw [dif_neg (not_not.mpr hns), hsKNorm_fun_zero s 4]; simp,
          fun _ _ => ⟨hsK_zero s 2, by rw [dif_neg (not_not.mpr hns), hsKNorm_fun_zero s 2]; simp⟩, fun u w huw => ?_⟩
        simp only [hsKEval_fun_zero, add_zero]
        have hz : ∀ a b' b2 a2, ((krewerasBlocks T).map fun B => krewerasBlockWeight p ![u, a, b', w, b2, a2] B).prod = 0 :=
          fun a b' b2 a2 => krewerasWeight_prod_eq_zero_of_same_ne p T ![u, a, b', w, b2, a2] hns huw
        simp [hz]
    choose Mt Et hMt_is hMt_bd hEt hEv using hper6
    let Rnat : (Fin 4 → ℕ) → ℂ := fun n => 16 * ∑ T : RootedCactus 6, Mt T n
    let Rerr (α_u α_v : Fin J₀) : (Fin 2 → ℕ) → ℂ := fun n => 16 * ∑ T : RootedCactus 6, Et T α_u α_v n
    have hsm_n := hsK_smul s (16 : ℂ) (hsK_finset_sum Finset.univ s Mt fun T _ => hMt_is T).1
    refine ⟨Rnat, Rerr, hsm_n.1, ?_, fun α_u α_v => ?_, fun u w huw => ?_⟩
    · rw [hsm_n.2, Complex.norm_ofNat]
      refine (mul_le_mul_of_nonneg_left ((hsK_finset_sum Finset.univ s Mt fun T _ => hMt_is T).2.trans
        (Finset.sum_le_sum fun T _ => hMt_bd T)) (by norm_num)).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]; dsimp only [CG_nat]; ring
    · have hsm_e := hsK_smul s (16 : ℂ) (hsK_finset_sum Finset.univ s (fun T => Et T α_u α_v) fun T _ => (hEt T α_u α_v).1).1
      refine ⟨hsm_e.1, ?_⟩
      rw [hsm_e.2, Complex.norm_ofNat]
      refine (mul_le_mul_of_nonneg_left ((hsK_finset_sum Finset.univ s _ fun T _ => (hEt T α_u α_v).1).2.trans
        (Finset.sum_le_sum fun T _ => (hEt T α_u α_v).2)) (by norm_num)).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; dsimp only [CG_err]; ring
    · unfold flatGammaRaw; rw [if_pos ⟨huw, hp_pos u, hp_pos w⟩]
      have hz4 : ∀ j : Fin 4, (![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] : Fin 4 → ℝ) j ∈
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
        fin_cases j <;> [exact coarseCentroid_mem hl hJ₀ _; exact coarseCentroid_mem hl hJ₀ _;
          exact newCellRep_mem hl hJ _; exact newCellRep_mem hl hJ _]
      have hz2 : ∀ j : Fin 2, (![newCellRep hl hJ u.2, newCellRep hl hJ w.2] : Fin 2 → ℝ) j ∈
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
        fin_cases j <;> exact newCellRep_mem hl hJ _
      dsimp only [Rnat, Rerr]
      rw [hsKEval_smul, hsKEval_smul, hsKEval_finset_sum Finset.univ hl hs2 Mt (fun T _ => hMt_is T) hz4,
        hsKEval_finset_sum Finset.univ hl hs2 (fun T => Et T u.1 w.1) (fun T _ => (hEt T u.1 w.1).1) hz2,
        ← mul_add, ← Finset.sum_add_distrib]
      have hrew : (∑ T : RootedCactus 6,
          (hsKEval lam (Mt T) ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] +
           hsKEval lam (Et T u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2])) =
          (((p u * p w : ℝ) : ℂ))⁻¹ * ∑ a, ∑ b', ∑ b2, ∑ a2,
            star (cellDressedTensor hl hJ a₁.toSub.val u a2 b2 w) *
            cellDressedTensor hl hJ a₂.toSub.val u a b' w *
            geodesicWordMeanFlatProb p m ![u, a, b', w, b2, a2] := by
        simp_rw [← hEv _ u w huw, ← Finset.mul_sum]
        congr 1; unfold geodesicWordMeanFlatProb geodesicWordMeanFlatProbPred
        simp only [↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b2 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun T _ => by ring
      rw [hrew]; ring
  obtain ⟨Rn1, Re1, hRn1_is, hRn1_bd, hRe1, hEv1⟩ := hraw χ η
  obtain ⟨Rn2, Re2, hRn2_is, hRn2_bd, hRe2, hEv2⟩ := hraw η χ
  let Gnat : (Fin 4 → ℕ) → ℂ := fun n => ((1 / 2 : ℝ) : ℂ) * (hsKRe Rn1 n + hsKRe Rn2 n)
  let Gerr (α_u α_v : Fin J₀) : (Fin 2 → ℕ) → ℂ := fun n => ((1 / 2 : ℝ) : ℂ) * (hsKRe (Re1 α_u α_v) n + hsKRe (Re2 α_u α_v) n)
  have hGn := hsK_smul s ((1 / 2 : ℝ) : ℂ) (hsK_add s (hsK_re s hRn1_is).1 (hsK_re s hRn2_is).1).1
  refine ⟨Gnat, Gerr, hGn.1, ?_, fun xs hxs => ?_, fun α_u α_v => ?_, fun u w huw => ?_⟩
  · rw [hGn.2, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := (hsK_add s (hsK_re s hRn1_is).1 (hsK_re s hRn2_is).1).2
    have h2 := (hsK_re s hRn1_is).2; have h3 := (hsK_re s hRn2_is).2
    linarith
  · dsimp only [Gnat]
    rw [hsKEval_smul, hsKEval_add hl hs2 (hsK_re s hRn1_is).1 (hsK_re s hRn2_is).1 hxs,
      hsKEval_re hl hs2 hRn1_is hxs, hsKEval_re hl hs2 hRn2_is hxs]
    simp
  · have hGe := hsK_smul s ((1 / 2 : ℝ) : ℂ) (hsK_add s (hsK_re s (hRe1 α_u α_v).1).1 (hsK_re s (hRe2 α_u α_v).1).1).1
    refine ⟨hGe.1, ?_⟩
    rw [hGe.2, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := (hsK_add s (hsK_re s (hRe1 α_u α_v).1).1 (hsK_re s (hRe2 α_u α_v).1).1).2
    have h2 := (hsK_re s (hRe1 α_u α_v).1).2; have h3 := (hsK_re s (hRe2 α_u α_v).1).2
    have h4 := (hRe1 α_u α_v).2; have h5 := (hRe2 α_u α_v).2
    linarith
  · have hz4 : ∀ j : Fin 4, (![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] : Fin 4 → ℝ) j ∈
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> [exact coarseCentroid_mem hl hJ₀ _; exact coarseCentroid_mem hl hJ₀ _;
        exact newCellRep_mem hl hJ _; exact newCellRep_mem hl hJ _]
    have hz2 : ∀ j : Fin 2, (![newCellRep hl hJ u.2, newCellRep hl hJ w.2] : Fin 2 → ℝ) j ∈
        Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> exact newCellRep_mem hl hJ _
    unfold flatGammaSymm; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Gnat, Gerr]
    rw [hsKEval_smul, hsKEval_smul, hsKEval_add hl hs2 (hsK_re s hRn1_is).1 (hsK_re s hRn2_is).1 hz4,
      hsKEval_add hl hs2 (hsK_re s (hRe1 u.1 w.1).1).1 (hsK_re s (hRe2 u.1 w.1).1).1 hz2,
      hsKEval_re hl hs2 hRn1_is hz4, hsKEval_re hl hs2 hRn2_is hz4,
      hsKEval_re hl hs2 (hRe1 u.1 w.1).1 hz2, hsKEval_re hl hs2 (hRe2 u.1 w.1).1 hz2,
      hEv1 u w huw, hEv2 u w huw, Complex.add_re, Complex.add_re]
    push_cast; ring

set_option maxHeartbeats 4000000 in
/-- **Master Smooth `HsKJet2` Decomposition of `symAlpha` and `symBeta` on `u ≠ v` (`p = wtPM_pos`):**
constructs fixed `r_sym > 0` and constants `M_sym, C_sym > 0` (independent of `D, h, J₀, J, θ`) such that
whenever `‖ξ‖ ≤ r_sym`, `‖v‖ ≤ 1`, `B_N0 ≤ hs1AlgConst lam s + 1`, and `(1 + B_M0)^4 * (ε_arr + J₀ d₀²)` is small:
1. `0 < 1 + symC sd u v ξ ξ` for ALL `u, v`;
2. There exist `alphaNat, betaNat : HsKJet2 4` (coordinates `(x_u, x_v, y_u, y_v)`) with `hsKJet2Norm s ≤ M_sym`
   and `alphaErr, betaErr : Fin J₀ → Fin J₀ → HsKJet2 2` (coordinates `(y_u, y_v)`) with
   `hsKJet2Norm s ≤ C_sym * (1 + B_M0)^4 * (ε_arr + J₀ d₀²)` uniformly in `(α_u, α_v)`,
   such that for EVERY `u ≠ v`:
   - `HasJet2At (fun t => symAlpha sd (ξ + t • v) u v) (hsKJet2Eval alphaNat ![x_u, x_v, y_u, y_v] + hsKJet2Eval (alphaErr u.1 v.1) ![y_u, y_v])`
   - `HasJet2At (fun t => symBeta sd (ξ + t • v) u v) (hsKJet2Eval betaNat ![x_u, x_v, y_u, y_v] + hsKJet2Eval (betaErr u.1 v.1) ![y_u, y_v])`! -/
theorem symAlpha_symBeta_jet2_decomp {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ (r_sym δ_sym M_sym C_sym : ℝ),
      0 < r_sym ∧ 0 < δ_sym ∧ 0 < M_sym ∧ 0 < C_sym ∧
      ∀ {J₀ J h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
        1 ≤ τ → 0 < b → τ * b ≤ 1 →
        ∀ (m : List (Fin J₀) → ℂ)
          (_hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
          (_hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
          {B_N0 B_M0 : ℝ} (_hBN0_nn : 0 ≤ B_N0) (_hBN0_le : B_N0 ≤ hs1AlgConst lam s + 1)
          (_hBM0_nn : 0 ≤ B_M0)
          (_hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
            hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G)
          (_hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
            hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f)
          (_hsmall_err : (1 + B_M0) ^ 4 * (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2) ≤ δ_sym)
          (ξ v : HsHead s h) (_hξ : ‖ξ‖ ≤ r_sym) (_hv : ‖v‖ ≤ 1),
        let p := wtPM_pos hl hJ₀ hJ τ b
        let sd := flatSymData hl (s := s) (h := h) hJ p m
        (∀ u w, 0 < 1 + symC sd u w ξ ξ) ∧
        ∃ (alphaNat betaNat : HsKJet2 4) (alphaErr betaErr : Fin J₀ → Fin J₀ → HsKJet2 2),
          IsHsKJet2 s alphaNat ∧ hsKJet2Norm s alphaNat ≤ M_sym ∧
          IsHsKJet2 s betaNat ∧ hsKJet2Norm s betaNat ≤ M_sym ∧
          (∀ α_u α_v, IsHsKJet2 s (alphaErr α_u α_v) ∧
            hsKJet2Norm s (alphaErr α_u α_v) ≤ C_sym * (1 + B_M0) ^ 4 *
              (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2)) ∧
          (∀ α_u α_v, IsHsKJet2 s (betaErr α_u α_v) ∧
            hsKJet2Norm s (betaErr α_u α_v) ≤ C_sym * (1 + B_M0) ^ 4 *
              (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2)) ∧
          (∀ u w : Fin J₀ × Fin J, u ≠ w →
            HasJet2At (fun t : ℝ => symAlpha sd (ξ + t • v) u w)
              ((hsKJet2Eval lam alphaNat ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
               (hsKJet2Eval lam (alphaErr u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2])) ∧
            HasJet2At (fun t : ℝ => symBeta sd (ξ + t • v) u w)
              ((hsKJet2Eval lam betaNat ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
               (hsKJet2Eval lam (betaErr u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]))) := by
  have hs2 : 2 ≤ s := by omega
  obtain ⟨CA_nat, CA_err, hCAn_nn, hCAe_nn, hA_all⟩ := flatA_hsK_decomp hl hs
  obtain ⟨CG_nat, CG_err, hCGn_nn, hCGe_nn, hG_all⟩ := flatGammaSymm_hsK_decomp hl hs
  let K4 := hsKAlgConst lam s 4
  let K2 := hsKAlgConst lam s 2
  have hK4 : 0 < K4 := hsKAlgConst_pos hl s 4
  have hK2 : 0 < K2 := hsKAlgConst_pos hl s 2
  let Fz : ℝ := (Real.sqrt 2 * qHermiteConst lam) ^ 2
  have hFz : 0 < Fz := by have := qHermiteConst_pos hl; positivity
  let MC_nat : ℝ := CG_nat + K4 * CA_nat ^ 2 + 1
  have hMC_pos : 0 < MC_nat := by dsimp only [MC_nat]; positivity
  -- Choose `r_sym ∈ (0, 1]` small enough that `max(K4, K2 * Fz) * MC_nat * r_sym^2 ≤ 1 / 16`!
  let r_sym : ℝ := min 1 ((16 * max K4 (K2 * Fz) * MC_nat)⁻¹)
  have hr_pos : 0 < r_sym := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hr_le1 : r_sym ≤ 1 := min_le_left _ _
  -- Error constant for `ΔC` when `‖ξ‖ ≤ 1, ‖v‖ ≤ 1`:
  let MC_err : ℝ := 4 * (CG_err + 2 * K2 * Fz * CA_nat * CA_err + K2 * CA_err ^ 2 + 1)
  have hMCe_pos : 0 < MC_err := by dsimp only [MC_err]; positivity
  -- Choose `δ_sym ∈ (0, 1]` small enough that `K2 * MC_err * δ_sym ≤ 1 / 16`!
  let δ_sym : ℝ := min 1 ((16 * K2 * MC_err)⁻¹)
  have hδ_pos : 0 < δ_sym := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hδ_le1 : δ_sym ≤ 1 := min_le_left _ _
  -- Fixed upper bounds `M_C`, `M_inv`, `M_sym`, `C_sym`:
  let M_C : ℝ := (4 * Fz + 4) * MC_nat + MC_err
  have hMC_nn : 0 ≤ M_C := by dsimp only [M_C]; positivity
  let M_inv : ℝ := 2 + 4 * K4 ^ 3 * (4 * MC_nat) + 12 * K4 ^ 6 * (4 * MC_nat) ^ 2 + 4 * K4 ^ 3 * (4 * MC_nat)
  have hMinv_pos : 0 < M_inv := by dsimp only [M_inv]; positivity
  let M_sym : ℝ := max M_inv (K4 * M_inv * (1 + 2 * CA_nat)) + 1
  let L_inv2 : ℝ := 4 * K2 + 300 * K2 ^ 8 * (1 + M_C) ^ 2
  have hLinv2_pos : 0 < L_inv2 := by dsimp only [L_inv2]; positivity
  let C_sym : ℝ := max (L_inv2 * MC_err)
    (K2 * (L_inv2 * MC_err) * (1 + 2 * Fz * CA_nat + 2 * CA_err) + K2 * (Fz * M_inv) * (2 * CA_err)) + 1
  refine ⟨r_sym, δ_sym, M_sym, C_sym, hr_pos, hδ_pos, by dsimp only [M_sym]; positivity, by dsimp only [C_sym]; positivity,
    fun {J₀ J h} hJ₀ hJ {τ b} hτ hb hθ1 m hm1 hdisc_le1 {B_N0 B_M0} hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 hsmall_err ξ v hξ hv => ?_⟩
  intro p sd
  let ε₂ : ℝ := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
  have hε₂_nn : 0 ≤ ε₂ := add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (by positivity)
  have hε_small : (1 + B_M0) ^ 4 * ε₂ ≤ δ_sym := hsmall_err
  have hε_le1 : (1 + B_M0) ^ 4 * ε₂ ≤ 1 := hε_small.trans hδ_le1
  have hξ_le1 : ‖ξ‖ ≤ 1 := hξ.trans hr_le1
  have hp_pos : ∀ z, 0 < p z := fun z => wtPM_pos_pos hl hJ₀ hJ (by linarith) hb z
  -- Step 4: Assemble `A`, `G`, `C`, `invSqrt`, `symAlpha`, `symBeta` as `HsKJet2 4` (`nat`) + `HsKJet2 2` (`err`)!
  obtain ⟨Aξ_n, Aξ_e, hAξn_is, hAξn_bd, hAξe, hAξ_ev⟩ := hA_all hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 ξ
  obtain ⟨Av_n, Av_e, hAvn_is, hAvn_bd, hAve, hAv_ev⟩ := hA_all hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 v
  obtain ⟨Gξξ_n, Gξξ_e, hGξξn_is, hGξξn_bd, hGξξn_im, hGξξe, hGξξ_ev⟩ := hG_all hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 ξ ξ
  obtain ⟨Gξv_n, Gξv_e, hGξvn_is, hGξvn_bd, hGξvn_im, hGξve, hGξv_ev⟩ := hG_all hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 ξ v
  obtain ⟨Gvv_n, Gvv_e, hGvvn_is, hGvvn_bd, hGvvn_im, hGvve, hGvv_ev⟩ := hG_all hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 v v
  let An : HsKJet2 4 := ⟨Aξ_n, Av_n, fun _ => 0⟩
  let Ae (α_u α_v : Fin J₀) : HsKJet2 2 := ⟨Aξ_e α_u α_v, Av_e α_u α_v, fun _ => 0⟩
  have hAn_is : IsHsKJet2 s An := ⟨hAξn_is, hAvn_is, hsK_zero s 4⟩
  have hAe_is : ∀ α_u α_v, IsHsKJet2 s (Ae α_u α_v) := fun α_u α_v =>
    ⟨(hAξe α_u α_v).1, (hAve α_u α_v).1, hsK_zero s 2⟩
  have hAn_bd : hsKJet2Norm s An ≤ 2 * CA_nat := by
    unfold hsKJet2Norm An; dsimp only; rw [hsKNorm_fun_zero s 4, add_zero]
    have h1 : hsKNorm s Aξ_n ≤ CA_nat := hAξn_bd.trans (mul_le_of_le_one_right hCAn_nn hξ_le1)
    have h2 : hsKNorm s Av_n ≤ CA_nat := hAvn_bd.trans (mul_le_of_le_one_right hCAn_nn hv)
    linarith
  have hAe_bd : ∀ α_u α_v, hsKJet2Norm s (Ae α_u α_v) ≤ 2 * CA_err * (1 + B_M0) ^ 4 * ε₂ := fun α_u α_v => by
    unfold hsKJet2Norm Ae; dsimp only; rw [hsKNorm_fun_zero s 2, add_zero]
    have h1 := (hAξe α_u α_v).2.trans (mul_le_of_le_one_right (by positivity) hξ_le1)
    have h2 := (hAve α_u α_v).2.trans (mul_le_of_le_one_right (by positivity) hv)
    linarith
  let Gn : HsKJet2 4 := ⟨Gξξ_n, fun n => (2 : ℂ) * Gξv_n n, Gvv_n⟩
  let Ge (α_u α_v : Fin J₀) : HsKJet2 2 := ⟨Gξξ_e α_u α_v, fun n => (2 : ℂ) * Gξv_e α_u α_v n, Gvv_e α_u α_v⟩
  have hGn_is : IsHsKJet2 s Gn := ⟨hGξξn_is, (hsK_smul s 2 hGξvn_is).1, hGvvn_is⟩
  have hGe_is : ∀ α_u α_v, IsHsKJet2 s (Ge α_u α_v) := fun α_u α_v =>
    ⟨(hGξξe α_u α_v).1, (hsK_smul s 2 (hGξve α_u α_v).1).1, (hGvve α_u α_v).1⟩
  let Cn : HsKJet2 4 := Gn.sub (hsKJet2Re (hsKJet2Mul hl (hsKJet2Conj An) An))
  let Afull (α_u α_v : Fin J₀) : HsKJet2 2 :=
    (hsKJet2Freeze lam An ![coarseCentroid hl hJ₀ α_u, coarseCentroid hl hJ₀ α_v]).add (Ae α_u α_v)
  let Gfull (α_u α_v : Fin J₀) : HsKJet2 2 :=
    (hsKJet2Freeze lam Gn ![coarseCentroid hl hJ₀ α_u, coarseCentroid hl hJ₀ α_v]).add (Ge α_u α_v)
  let Cfull (α_u α_v : Fin J₀) : HsKJet2 2 :=
    (Gfull α_u α_v).sub (hsKJet2Re (hsKJet2Mul hl (hsKJet2Conj (Afull α_u α_v)) (Afull α_u α_v)))
  let Cfz (α_u α_v : Fin J₀) : HsKJet2 2 :=
    hsKJet2Freeze lam Cn ![coarseCentroid hl hJ₀ α_u, coarseCentroid hl hJ₀ α_v]
  -- Check `IsHsKJet2 s Cn`, `hsKNorm s Cn.c0 ≤ MC_nat * r_sym^2`, `hsKJet2Norm s Cn ≤ 4 * MC_nat`:
  have hAn_mul := hsKJet2_mul hl hs (hsKJet2_conj s hAn_is).1 hAn_is
  have hCn_is : IsHsKJet2 s Cn := (hsKJet2_sub s hGn_is (hsKJet2_re s hAn_mul.1).1).1
  have hCn_c0 : hsKNorm s Cn.c0 ≤ MC_nat * r_sym ^ 2 := by
    dsimp only [Cn, Jet2.sub, hsKJet2Re, hsKJet2Mul, hsKJet2Conj, Gn, An]
    have hm0 := hsK_mul hl hs (hsK_conj s hAξn_is).1 hAξn_is
    have hs1 := (hsK_sub s hGξξn_is (hsK_re s hm0.1).1).2
    have h1 : hsKNorm s Gξξ_n ≤ CG_nat * r_sym ^ 2 :=
      hGξξn_bd.trans (by rw [sq, ← mul_assoc]; exact mul_le_mul (mul_le_mul_of_nonneg_left hξ hCGn_nn) hξ (norm_nonneg _) (by positivity))
    have h2 : hsKNorm s (hsKRe (hsKMul hl (fun n => star (Aξ_n n)) Aξ_n)) ≤ K4 * CA_nat ^ 2 * r_sym ^ 2 := by
      refine (hsK_re s hm0.1).2.trans (hm0.2.trans ?_)
      rw [(hsK_conj s hAξn_is).2]
      calc K4 * hsKNorm s Aξ_n * hsKNorm s Aξ_n
          ≤ K4 * (CA_nat * r_sym) * (CA_nat * r_sym) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hAξn_bd.trans (mul_le_mul_of_nonneg_left hξ hCAn_nn)) hK4.le)
              (hAξn_bd.trans (mul_le_mul_of_nonneg_left hξ hCAn_nn)) (hsKNorm_nonneg s _) (by positivity)
        _ = K4 * CA_nat ^ 2 * r_sym ^ 2 := by ring
    calc hsKNorm s (fun n => Gξξ_n n - hsKRe (hsKMul hl (fun l => star (Aξ_n l)) Aξ_n) n)
        ≤ hsKNorm s Gξξ_n + hsKNorm s (hsKRe (hsKMul hl (fun l => star (Aξ_n l)) Aξ_n)) := hs1
      _ ≤ CG_nat * r_sym ^ 2 + K4 * CA_nat ^ 2 * r_sym ^ 2 := add_le_add h1 h2
      _ = (CG_nat + K4 * CA_nat ^ 2) * r_sym ^ 2 := by ring
      _ ≤ MC_nat * r_sym ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [MC_nat]; linarith) (sq_nonneg _)
  have hCn_bd : hsKJet2Norm s Cn ≤ 4 * MC_nat := by
    have hGn_bd : hsKJet2Norm s Gn ≤ 4 * CG_nat := by
      unfold hsKJet2Norm Gn; dsimp only
      rw [(hsK_smul s 2 hGξvn_is).2, Complex.norm_ofNat]
      have h1 : hsKNorm s Gξξ_n ≤ CG_nat :=
        hGξξn_bd.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right hCGn_nn (mul_le_one₀ hξ_le1 (norm_nonneg _) hξ_le1))
      have h2 : hsKNorm s Gξv_n ≤ CG_nat :=
        hGξvn_bd.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right hCGn_nn (mul_le_one₀ hξ_le1 (norm_nonneg _) hv))
      have h3 : hsKNorm s Gvv_n ≤ CG_nat :=
        hGvvn_bd.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right hCGn_nn (mul_le_one₀ hv (norm_nonneg _) hv))
      linarith
    have hAm : hsKJet2Norm s (hsKJet2Re (hsKJet2Mul hl (hsKJet2Conj An) An)) ≤ 4 * K4 * CA_nat ^ 2 := by
      refine (hsKJet2_re s hAn_mul.1).2.trans (hAn_mul.2.trans ?_)
      rw [(hsKJet2_conj s hAn_is).2]
      calc K4 * hsKJet2Norm s An * hsKJet2Norm s An
          ≤ K4 * (2 * CA_nat) * (2 * CA_nat) := mul_le_mul (mul_le_mul_of_nonneg_left hAn_bd hK4.le) hAn_bd (hsKJet2Norm_nonneg s _) (by positivity)
        _ = 4 * K4 * CA_nat ^ 2 := by ring
    have hsub := (hsKJet2_sub s hGn_is (hsKJet2_re s hAn_mul.1).1).2
    dsimp only [MC_nat]; linarith
  have hCn_small : K4 * hsKNorm s Cn.c0 ≤ 1 / 16 := by
    have hr2 : r_sym ^ 2 ≤ r_sym := by rw [sq]; exact mul_le_of_le_one_right hr_pos.le hr_le1
    have hle1 : K4 * (MC_nat * r_sym ^ 2) ≤ (max K4 (K2 * Fz) * MC_nat) * r_sym := by
      have hK4m : K4 ≤ max K4 (K2 * Fz) := le_max_left _ _
      calc K4 * (MC_nat * r_sym ^ 2) ≤ max K4 (K2 * Fz) * (MC_nat * r_sym) :=
            mul_le_mul hK4m (mul_le_mul_of_nonneg_left hr2 hMC_pos.le) (by positivity) (by positivity)
        _ = _ := by ring
    have hr_inv : r_sym ≤ (16 * max K4 (K2 * Fz) * MC_nat)⁻¹ := min_le_right _ _
    have hle2 : (max K4 (K2 * Fz) * MC_nat) * r_sym ≤ 1 / 16 := by
      calc (max K4 (K2 * Fz) * MC_nat) * r_sym
          ≤ (max K4 (K2 * Fz) * MC_nat) * (16 * max K4 (K2 * Fz) * MC_nat)⁻¹ :=
            mul_le_mul_of_nonneg_left hr_inv (by positivity)
        _ = 1 / 16 := by field_simp [(by positivity : 0 < max K4 (K2 * Fz) * MC_nat).ne']
    exact (mul_le_mul_of_nonneg_left hCn_c0 hK4.le).trans (hle1.trans hle2)
  -- For every `(α_u, α_v)`, compare `Cfull` against `Cfz_alg` (frozen `Gn` minus `Re(conj(fz An) * fz An)`)!
  let Cfz_alg (α_u α_v : Fin J₀) : HsKJet2 2 :=
    let xuv : Fin 2 → ℝ := ![coarseCentroid hl hJ₀ α_u, coarseCentroid hl hJ₀ α_v]
    (hsKJet2Freeze (k := 2) lam Gn xuv).sub (hsKJet2Re (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuv)) (hsKJet2Freeze (k := 2) lam An xuv)))
  have hCdiff : ∀ α_u α_v,
      IsHsKJet2 s (Cfull α_u α_v) ∧ IsHsKJet2 s (Cfz_alg α_u α_v) ∧
      hsKJet2Norm s (Cfull α_u α_v) ≤ M_C ∧ hsKJet2Norm s (Cfz_alg α_u α_v) ≤ M_C ∧
      K2 * hsKNorm s (Cfz_alg α_u α_v).c0 ≤ 1 / 16 ∧
      K2 * hsKNorm s (Cfull α_u α_v).c0 ≤ 1 / 8 ∧
      hsKJet2Norm s ((Cfull α_u α_v).sub (Cfz_alg α_u α_v)) ≤ MC_err * (1 + B_M0) ^ 4 * ε₂ := fun α_u α_v => by
    let xuv : Fin 2 → ℝ := ![coarseCentroid hl hJ₀ α_u, coarseCentroid hl hJ₀ α_v]
    have hxuv : ∀ j : Fin 2, xuv j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> exact coarseCentroid_mem hl hJ₀ _
    have hAn_fz := hsKJet2_freeze_bound (k := 2) hl hs2 hAn_is hxuv
    have hGn_fz := hsKJet2_freeze_bound (k := 2) hl hs2 hGn_is hxuv
    have hAf_is : IsHsKJet2 s (Afull α_u α_v) := (hsKJet2_add s hAn_fz.1 (hAe_is α_u α_v)).1
    have hGf_is : IsHsKJet2 s (Gfull α_u α_v) := (hsKJet2_add s hGn_fz.1 (hGe_is α_u α_v)).1
    have hCf_is : IsHsKJet2 s (Cfull α_u α_v) :=
      (hsKJet2_sub s hGf_is (hsKJet2_re s (hsKJet2_mul hl hs (hsKJet2_conj s hAf_is).1 hAf_is).1).1).1
    have hCa_is : IsHsKJet2 s (Cfz_alg α_u α_v) :=
      (hsKJet2_sub s hGn_fz.1 (hsKJet2_re s (hsKJet2_mul hl hs (hsKJet2_conj s hAn_fz.1).1 hAn_fz.1).1).1).1
    have hGe_bd : hsKJet2Norm s (Ge α_u α_v) ≤ 4 * CG_err * (1 + B_M0) ^ 4 * ε₂ := by
      unfold hsKJet2Norm Ge; dsimp only
      rw [(hsK_smul s 2 (hGξve α_u α_v).1).2, Complex.norm_ofNat]
      have h1 : hsKNorm s (Gξξ_e α_u α_v) ≤ CG_err * (1 + B_M0) ^ 4 * ε₂ :=
        (hGξξe α_u α_v).2.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hξ_le1 (norm_nonneg _) hξ_le1))
      have h2 : hsKNorm s (Gξv_e α_u α_v) ≤ CG_err * (1 + B_M0) ^ 4 * ε₂ :=
        (hGξve α_u α_v).2.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hξ_le1 (norm_nonneg _) hv))
      have h3 : hsKNorm s (Gvv_e α_u α_v) ≤ CG_err * (1 + B_M0) ^ 4 * ε₂ :=
        (hGvve α_u α_v).2.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hv (norm_nonneg _) hv))
      linarith
    -- Difference `Cfull - Cfz_alg = Ge - Re(conj(Ae)*fz(An) + conj(fz(An))*Ae + conj(Ae)*Ae)`!
    have hqDiag_sum : ∀ {F : ℕ → ℕ → ℂ} (_hF : IsHs2 s F) (r : ℕ),
        Summable (fun p : ℕ × ℕ => F p.1 p.2 * ((tripleQH hl p.1 p.2 r : ℝ) : ℂ)) := fun {F} hF r => by
      have hinv2 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
        simpa [Function.comp_def, Nat.cast_succ] using (Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)).comp_injective Nat.succ_injective
      have hprod : Summable (fun p : ℕ × ℕ => (qHermiteConst lam * hs2Norm s F) * ((((p.1 : ℝ) + 1) ^ 2)⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹)) :=
        (hinv2.mul_of_nonneg hinv2 (fun _ => by positivity) (fun _ => by positivity)).mul_left _
      refine Summable.of_norm_bounded hprod fun p => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htq : |tripleQH hl p.1 p.2 r| ≤ qHermiteConst lam * ((p.1 : ℝ) + 1) := tripleQH_abs_le hl p.1 p.2 r
      have hle_pt : ((p.1 : ℝ) + 1) ^ s * ((p.2 : ℝ) + 1) ^ s * ‖F p.1 p.2‖ ≤ hs2Norm s F := by
        have hsq : (((p.1 : ℝ) + 1) ^ s * ((p.2 : ℝ) + 1) ^ s * ‖F p.1 p.2‖) ^ 2 ≤ hs2NormSq s F := by
          have hle := Summable.le_tsum hF p (fun _ _ => by positivity)
          exact hle.trans_eq' (by ring)
        exact (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (by positivity))
      have ha1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
      have hb1 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
      have hpa : ((p.1 : ℝ) + 1) ^ 3 ≤ ((p.1 : ℝ) + 1) ^ s := pow_le_pow_right₀ ha1 hs
      have hpb : ((p.2 : ℝ) + 1) ^ 2 ≤ ((p.2 : ℝ) + 1) ^ s := pow_le_pow_right₀ hb1 (by omega)
      have hF_bd : ‖F p.1 p.2‖ ≤ hs2Norm s F * (((p.1 : ℝ) + 1) ^ 3)⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹ := by
        have h1 : ((p.1 : ℝ) + 1) ^ 3 * ((p.2 : ℝ) + 1) ^ 2 * ‖F p.1 p.2‖ ≤ hs2Norm s F :=
          (mul_le_mul_of_nonneg_right (mul_le_mul hpa hpb (by positivity) (by positivity)) (norm_nonneg _)).trans hle_pt
        have hpos : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ 3 * ((p.2 : ℝ) + 1) ^ 2 := by positivity
        calc ‖F p.1 p.2‖ ≤ hs2Norm s F / (((p.1 : ℝ) + 1) ^ 3 * ((p.2 : ℝ) + 1) ^ 2) :=
              (le_div_iff₀ hpos).mpr (by linarith)
          _ = hs2Norm s F * (((p.1 : ℝ) + 1) ^ 3)⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, mul_assoc]
      calc ‖F p.1 p.2‖ * |tripleQH hl p.1 p.2 r|
          ≤ (hs2Norm s F * (((p.1 : ℝ) + 1) ^ 3)⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹) * (qHermiteConst lam * ((p.1 : ℝ) + 1)) :=
            mul_le_mul hF_bd htq (abs_nonneg _) (by have := hs2Norm_nonneg s F; positivity)
        _ = (qHermiteConst lam * hs2Norm s F) * ((((p.1 : ℝ) + 1) ^ 2)⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹) := by
            have hap : ((p.1 : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hap]
    have hqDiag_add : ∀ {F₁ F₂ : ℕ → ℕ → ℂ}, IsHs2 s F₁ → IsHs2 s F₂ → ∀ r,
        qHermDiag hl (fun a b => F₁ a b + F₂ a b) r = qHermDiag hl F₁ r + qHermDiag hl F₂ r := fun h1 h2 r => by
      unfold qHermDiag; simp_rw [add_mul]; exact (hqDiag_sum h1 r).tsum_add (hqDiag_sum h2 r)
    have hslice_cons : ∀ {m : ℕ} {F : (Fin (m + 1) → ℕ) → ℂ}, IsHsK s F → ∀ a, IsHsK s (fun t => F (Fin.cons a t)) := by
      intro m F hF a
      have hFp : Summable (fun p : ℕ × (Fin m → ℕ) => ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)) :=
        (hF.comp_injective (finConsNatEquiv m).symm.injective).congr fun p => by
          change hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2 =
            ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)
          unfold hsKWeight; rw [Fin.prod_univ_succ]; simp; ring
      have h1 := ((summable_prod_of_nonneg (fun p : ℕ × (Fin m → ℕ) => by have := hsKWeight_pos s p.2; positivity)).mp hFp).1 a
      exact (h1.mul_left (((a : ℝ) + 1) ^ (2 * s))⁻¹).congr fun t => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hhs2_mul : ∀ {m : ℕ} {F G : (Fin (m + 1) → ℕ) → ℂ}, IsHsK s F → IsHsK s G →
        ∀ tail : Fin m → ℕ, IsHs2 s (fun a b => hsKMul hl (fun t => F (Fin.cons a t)) (fun t => G (Fin.cons b t)) tail) := by
      intro m F G hF hG tail
      have hF1 : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => F (Fin.cons a t))) := by
        have hFp := (hF.comp_injective (finConsNatEquiv m).symm.injective).congr fun p : ℕ × (Fin m → ℕ) => by
          change hsKWeight s (Fin.cons p.1 p.2) * ‖F (Fin.cons p.1 p.2)‖ ^ 2 =
            ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖F (Fin.cons p.1 p.2)‖ ^ 2)
          unfold hsKWeight; rw [Fin.prod_univ_succ]; simp; ring
        exact ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hFp).2.congr
          fun a => by dsimp only; rw [tsum_mul_left]; rfl
      have hG1 : Summable (fun b : ℕ => ((b : ℝ) + 1) ^ (2 * s) * hsKNormSq s (fun t => G (Fin.cons b t))) := by
        have hGp := (hG.comp_injective (finConsNatEquiv m).symm.injective).congr fun p : ℕ × (Fin m → ℕ) => by
          change hsKWeight s (Fin.cons p.1 p.2) * ‖G (Fin.cons p.1 p.2)‖ ^ 2 =
            ((p.1 : ℝ) + 1) ^ (2 * s) * (hsKWeight s p.2 * ‖G (Fin.cons p.1 p.2)‖ ^ 2)
          unfold hsKWeight; rw [Fin.prod_univ_succ]; simp; ring
        exact ((summable_prod_of_nonneg (fun p => by have := hsKWeight_pos s p.2; positivity)).mp hGp).2.congr
          fun b => by dsimp only; rw [tsum_mul_left]; rfl
      have hprod := (hF1.mul_of_nonneg hG1 (fun _ => mul_nonneg (by positivity) (hsKNormSq_nonneg s _))
        (fun _ => mul_nonneg (by positivity) (hsKNormSq_nonneg s _))).mul_left ((hsKAlgConst lam s m) ^ 2 * (hsKWeight s tail)⁻¹)
      refine hprod.of_nonneg_of_le (fun _ => by positivity) fun p => ?_
      have hm := hsK_mul hl hs (hslice_cons hF p.1) (hslice_cons hG p.2)
      have hle_t := Summable.le_tsum hm.1 tail (fun _ _ => mul_nonneg (hsKWeight_pos s _).le (sq_nonneg _))
      have hnorm_sq : ‖hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t)) tail‖ ^ 2 ≤
          (hsKWeight s tail)⁻¹ * (hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) *
            hsKNormSq s (fun t => G (Fin.cons p.2 t))) := by
        have hsq : hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t))) ≤
            hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) *
              hsKNormSq s (fun t => G (Fin.cons p.2 t)) := by
          have h1 := pow_le_pow_left₀ (hsKNorm_nonneg s _) hm.2 2
          rwa [hsKNorm, Real.sq_sqrt (hsKNormSq_nonneg s _), mul_pow, mul_pow,
            hsKNorm, Real.sq_sqrt (hsKNormSq_nonneg s _), hsKNorm, Real.sq_sqrt (hsKNormSq_nonneg s _)] at h1
        have hwt := hsKWeight_pos s tail
        calc _ ≤ (hsKWeight s tail)⁻¹ * hsKNormSq s (hsKMul hl (fun t => F (Fin.cons p.1 t)) (fun t => G (Fin.cons p.2 t))) :=
              (le_inv_mul_iff₀ hwt).mpr hle_t
          _ ≤ _ := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hwt.le)
      calc ((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) * _
          ≤ ((p.1 : ℝ) + 1) ^ (2 * s) * ((p.2 : ℝ) + 1) ^ (2 * s) *
              ((hsKWeight s tail)⁻¹ * (hsKAlgConst lam s m ^ 2 * hsKNormSq s (fun t => F (Fin.cons p.1 t)) *
                hsKNormSq s (fun t => G (Fin.cons p.2 t)))) := mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
        _ = _ := by ring
    have hhsKMul_add_left : ∀ {k : ℕ} {F₁ F₂ G : (Fin k → ℕ) → ℂ}, IsHsK s F₁ → IsHsK s F₂ → IsHsK s G →
        hsKMul hl (fun n => F₁ n + F₂ n) G = fun n => hsKMul hl F₁ G n + hsKMul hl F₂ G n := by
      intro k; induction k with
      | zero => intro F₁ F₂ G _ _ _; funext n; simp [hsKMul, add_mul]
      | succ m ih =>
        intro F₁ F₂ G h1 h2 hG; funext n; unfold hsKMul
        have harg : (fun a b => hsKMul hl (fun t => F₁ (Fin.cons a t) + F₂ (Fin.cons a t)) (fun t => G (Fin.cons b t)) (fun j => n j.succ)) =
            fun a b => hsKMul hl (fun t => F₁ (Fin.cons a t)) (fun t => G (Fin.cons b t)) (fun j => n j.succ) +
              hsKMul hl (fun t => F₂ (Fin.cons a t)) (fun t => G (Fin.cons b t)) (fun j => n j.succ) := by
          funext a b; exact congrFun (ih (hslice_cons h1 a) (hslice_cons h2 a) (hslice_cons hG b)) _
        rw [harg]; exact hqDiag_add (hhs2_mul h1 hG _) (hhs2_mul h2 hG _) (n 0)
    have hhsKMul_add_right : ∀ {k : ℕ} {F G₁ G₂ : (Fin k → ℕ) → ℂ}, IsHsK s F → IsHsK s G₁ → IsHsK s G₂ →
        hsKMul hl F (fun n => G₁ n + G₂ n) = fun n => hsKMul hl F G₁ n + hsKMul hl F G₂ n := by
      intro k; induction k with
      | zero => intro F G₁ G₂ _ _ _; funext n; simp [hsKMul, mul_add]
      | succ m ih =>
        intro F G₁ G₂ hF h1 h2; funext n; unfold hsKMul
        have harg : (fun a b => hsKMul hl (fun t => F (Fin.cons a t)) (fun t => G₁ (Fin.cons b t) + G₂ (Fin.cons b t)) (fun j => n j.succ)) =
            fun a b => hsKMul hl (fun t => F (Fin.cons a t)) (fun t => G₁ (Fin.cons b t)) (fun j => n j.succ) +
              hsKMul hl (fun t => F (Fin.cons a t)) (fun t => G₂ (Fin.cons b t)) (fun j => n j.succ) := by
          funext a b; exact congrFun (ih (hslice_cons hF a) (hslice_cons h1 b) (hslice_cons h2 b)) _
        rw [harg]; exact hqDiag_add (hhs2_mul hF h1 _) (hhs2_mul hF h2 _) (n 0)
    have hdiff_eq : (Cfull α_u α_v).sub (Cfz_alg α_u α_v) =
        (Ge α_u α_v).sub (hsKJet2Re
          (((hsKJet2Mul hl (hsKJet2Conj (Ae α_u α_v)) (hsKJet2Freeze (k := 2) lam An xuv)).add
            (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuv)) (Ae α_u α_v))).add
           (hsKJet2Mul hl (hsKJet2Conj (Ae α_u α_v)) (Ae α_u α_v)))) := by
      have hre_sub_pt : ∀ (X Y : (Fin 2 → ℕ) → ℂ) (n : Fin 2 → ℕ),
          hsKRe X n - hsKRe Y n = hsKRe (fun m => X m - Y m) n := fun X Y n => by
        unfold hsKRe; rw [star_sub]; ring
      have hsub_cancel : ∀ a b c d : ℂ, (a + b - c) - (a - d) = b - (c - d) := fun _ _ _ _ => by ring
      have hm_exp : ∀ {P Q R S : (Fin 2 → ℕ) → ℂ}, IsHsK s P → IsHsK s Q → IsHsK s R → IsHsK s S →
          (fun n => hsKMul hl (fun l => star (P l + Q l)) (fun l => R l + S l) n - hsKMul hl (fun l => star (P l)) R n) =
          fun n => hsKMul hl (fun l => star (Q l)) R n + hsKMul hl (fun l => star (P l)) S n + hsKMul hl (fun l => star (Q l)) S n := by
        intro P Q R S hP hQ hR hS
        have hP' := (hsK_conj s hP).1; have hQ' := (hsK_conj s hQ).1
        have hst : (fun l => star (P l + Q l)) = fun l => star (P l) + star (Q l) := funext fun l => star_add _ _
        funext n; rw [hst]
        have h1 := congrFun (hhsKMul_add_left hP' hQ' (hsK_add s hR hS).1) n
        have h2 := congrFun (hhsKMul_add_right hP' hR hS) n
        have h3 := congrFun (hhsKMul_add_right hQ' hR hS) n
        rw [h1, h2, h3]; ring
      ext n
      · dsimp only [Cfull, Cfz_alg, Gfull, Afull, Jet2.sub, Jet2.add, hsKJet2Re, hsKJet2Mul, hsKJet2Conj, hsKJet2Freeze]
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [hsub_cancel, hre_sub_pt]; congr 2; funext l
        exact congrFun (hm_exp hAn_fz.1.1 (hAe_is α_u α_v).1 hAn_fz.1.1 (hAe_is α_u α_v).1) l
      · dsimp only [Cfull, Cfz_alg, Gfull, Afull, Jet2.sub, Jet2.add, hsKJet2Re, hsKJet2Mul, hsKJet2Conj, hsKJet2Freeze]
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [hsub_cancel, hre_sub_pt]; congr 2; funext l
        simp only [Pi.add_apply]
        have ha := congrFun (hm_exp hAn_fz.1.2.1 (hAe_is α_u α_v).2.1 hAn_fz.1.1 (hAe_is α_u α_v).1) l
        have hb := congrFun (hm_exp hAn_fz.1.1 (hAe_is α_u α_v).1 hAn_fz.1.2.1 (hAe_is α_u α_v).2.1) l
        dsimp only [hsKJet2Freeze] at ha hb
        linear_combination ha + hb
      · dsimp only [Cfull, Cfz_alg, Gfull, Afull, Jet2.sub, Jet2.add, hsKJet2Re, hsKJet2Mul, hsKJet2Conj, hsKJet2Freeze]
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [hsub_cancel, hre_sub_pt]; congr 2; funext l
        simp only [Pi.add_apply]
        have ha := congrFun (hm_exp hAn_fz.1.2.2 (hAe_is α_u α_v).2.2 hAn_fz.1.1 (hAe_is α_u α_v).1) l
        have hb := congrFun (hm_exp hAn_fz.1.2.1 (hAe_is α_u α_v).2.1 hAn_fz.1.2.1 (hAe_is α_u α_v).2.1) l
        have hc := congrFun (hm_exp hAn_fz.1.1 (hAe_is α_u α_v).1 hAn_fz.1.2.2 (hAe_is α_u α_v).2.2) l
        dsimp only [hsKJet2Freeze] at ha hb hc
        linear_combination ha + hb + hc
    have hCdiff_bd : hsKJet2Norm s ((Cfull α_u α_v).sub (Cfz_alg α_u α_v)) ≤ MC_err * (1 + B_M0) ^ 4 * ε₂ := by
      rw [hdiff_eq]
      have hm1 := hsKJet2_mul hl hs (hsKJet2_conj s (hAe_is α_u α_v)).1 hAn_fz.1
      have hm2 := hsKJet2_mul hl hs (hsKJet2_conj s hAn_fz.1).1 (hAe_is α_u α_v)
      have hm3 := hsKJet2_mul hl hs (hsKJet2_conj s (hAe_is α_u α_v)).1 (hAe_is α_u α_v)
      have hadd1 := hsKJet2_add s hm1.1 hm2.1
      have hadd2 := hsKJet2_add s hadd1.1 hm3.1
      have hre := hsKJet2_re s hadd2.1
      have hsub := hsKJet2_sub s (hGe_is α_u α_v) hre.1
      have hAn_fz_bd : hsKJet2Norm s (hsKJet2Freeze (k := 2) lam An xuv) ≤ Fz * (2 * CA_nat) := by
        exact hAn_fz.2.trans (mul_le_mul_of_nonneg_left hAn_bd hFz.le)
      have h1BM_nn : 0 ≤ (1 + B_M0) ^ 4 := pow_nonneg (by linarith) 4
      have hfac_e_nn : 0 ≤ (1 + B_M0) ^ 4 * ε₂ := mul_nonneg h1BM_nn hε₂_nn
      have hK2Ae_nn : 0 ≤ K2 * (2 * CA_err * (1 + B_M0) ^ 4 * ε₂) := by
        have : 0 ≤ 2 * CA_err := by linarith
        exact mul_nonneg hK2.le (by rw [mul_assoc (2 * CA_err)]; exact mul_nonneg this hfac_e_nn)
      have hK2An_nn : 0 ≤ K2 * (Fz * (2 * CA_nat)) :=
        mul_nonneg hK2.le (mul_nonneg hFz.le (by linarith))
      have hm1_bd : hsKJet2Norm s (hsKJet2Mul hl (hsKJet2Conj (Ae α_u α_v)) (hsKJet2Freeze (k := 2) lam An xuv)) ≤
          4 * K2 * Fz * CA_nat * CA_err * (1 + B_M0) ^ 4 * ε₂ := by
        refine hm1.2.trans ?_; rw [(hsKJet2_conj s (hAe_is α_u α_v)).2]
        calc K2 * hsKJet2Norm s (Ae α_u α_v) * hsKJet2Norm s (hsKJet2Freeze (k := 2) lam An xuv)
            ≤ K2 * (2 * CA_err * (1 + B_M0) ^ 4 * ε₂) * (Fz * (2 * CA_nat)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hAe_bd α_u α_v) hK2.le) hAn_fz_bd (hsKJet2Norm_nonneg s _) hK2Ae_nn
          _ = _ := by ring
      have hm2_bd : hsKJet2Norm s (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuv)) (Ae α_u α_v)) ≤
          4 * K2 * Fz * CA_nat * CA_err * (1 + B_M0) ^ 4 * ε₂ := by
        refine hm2.2.trans ?_; rw [(hsKJet2_conj s hAn_fz.1).2]
        calc K2 * hsKJet2Norm s (hsKJet2Freeze (k := 2) lam An xuv) * hsKJet2Norm s (Ae α_u α_v)
            ≤ K2 * (Fz * (2 * CA_nat)) * (2 * CA_err * (1 + B_M0) ^ 4 * ε₂) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hAn_fz_bd hK2.le) (hAe_bd α_u α_v) (hsKJet2Norm_nonneg s _) hK2An_nn
          _ = _ := by ring
      have hm3_bd : hsKJet2Norm s (hsKJet2Mul hl (hsKJet2Conj (Ae α_u α_v)) (Ae α_u α_v)) ≤
          4 * K2 * CA_err ^ 2 * (1 + B_M0) ^ 4 * ε₂ := by
        refine hm3.2.trans ?_; rw [(hsKJet2_conj s (hAe_is α_u α_v)).2]
        have hsq : ((1 + B_M0) ^ 4 * ε₂) ^ 2 ≤ (1 + B_M0) ^ 4 * ε₂ := by
          rw [sq]; exact mul_le_of_le_one_right hfac_e_nn hε_le1
        calc K2 * hsKJet2Norm s (Ae α_u α_v) * hsKJet2Norm s (Ae α_u α_v)
            ≤ K2 * (2 * CA_err * (1 + B_M0) ^ 4 * ε₂) * (2 * CA_err * (1 + B_M0) ^ 4 * ε₂) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hAe_bd α_u α_v) hK2.le) (hAe_bd α_u α_v) (hsKJet2Norm_nonneg s _) hK2Ae_nn
          _ = 4 * K2 * CA_err ^ 2 * ((1 + B_M0) ^ 4 * ε₂) ^ 2 := by ring
          _ ≤ 4 * K2 * CA_err ^ 2 * ((1 + B_M0) ^ 4 * ε₂) :=
              mul_le_mul_of_nonneg_left hsq (mul_nonneg (by linarith) (sq_nonneg CA_err))
          _ = _ := by ring
      have htot : hsKJet2Norm s ((Ge α_u α_v).sub (hsKJet2Re
            (((hsKJet2Mul hl (hsKJet2Conj (Ae α_u α_v)) (hsKJet2Freeze (k := 2) lam An xuv)).add
              (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuv)) (Ae α_u α_v))).add
             (hsKJet2Mul hl (hsKJet2Conj (Ae α_u α_v)) (Ae α_u α_v))))) ≤
          (4 * CG_err + 8 * K2 * Fz * CA_nat * CA_err + 4 * K2 * CA_err ^ 2) * (1 + B_M0) ^ 4 * ε₂ := by
        linarith [hsub.2, hre.2, hadd2.2, hadd1.2, hGe_bd, hm1_bd, hm2_bd, hm3_bd]
      refine htot.trans ?_; dsimp only [MC_err]
      have hcoef : 4 * CG_err + 8 * K2 * Fz * CA_nat * CA_err + 4 * K2 * CA_err ^ 2 ≤
          4 * (CG_err + 2 * K2 * Fz * CA_nat * CA_err + K2 * CA_err ^ 2 + 1) := by linarith
      calc (4 * CG_err + 8 * K2 * Fz * CA_nat * CA_err + 4 * K2 * CA_err ^ 2) * (1 + B_M0) ^ 4 * ε₂
          = (4 * CG_err + 8 * K2 * Fz * CA_nat * CA_err + 4 * K2 * CA_err ^ 2) * ((1 + B_M0) ^ 4 * ε₂) := by ring
        _ ≤ 4 * (CG_err + 2 * K2 * Fz * CA_nat * CA_err + K2 * CA_err ^ 2 + 1) * ((1 + B_M0) ^ 4 * ε₂) :=
            mul_le_mul_of_nonneg_right hcoef hfac_e_nn
        _ = _ := by ring
    -- Smallness of `Cfz_alg.c0` (`K2 * ‖Cfz_alg.c0‖ ≤ 1/16`) using `K2 * Fz * MC_nat * r_sym^2 ≤ 1/16`!
    -- Wait: notice `K2 * Fz^2 * CA_nat^2` vs `K4 * CA_nat^2`: since `Fz = (√2 B_q)^2 ≤ (hs1AlgConst)^2`, `K2 * Fz = (hs1)^2 * Fz ≤ (hs1)^4 = K4`!
    have hFz_le : Fz ≤ (hs1AlgConst lam s) ^ 2 := by
      have h1 : Real.sqrt 2 * qHermiteConst lam ≤ hs1AlgConst lam s := by
        unfold hs1AlgConst
        have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (s + 3) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (s + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul_of_nonneg_right (hsq.trans h2) (qHermiteConst_pos hl).le
      exact pow_le_pow_left₀ (by have := qHermiteConst_pos hl; positivity) h1 2
    have hK2Fz_le_K4 : K2 * Fz ≤ K4 := by
      dsimp only [K2, K4, hsKAlgConst]
      calc (hs1AlgConst lam s) ^ 2 * Fz ≤ (hs1AlgConst lam s) ^ 2 * (hs1AlgConst lam s) ^ 2 :=
            mul_le_mul_of_nonneg_left hFz_le (by positivity)
        _ = (hs1AlgConst lam s) ^ 4 := by ring
    have hCa_c0 : K2 * hsKNorm s (Cfz_alg α_u α_v).c0 ≤ 1 / 16 := by
      have hGf0 := hsK_freeze_bound (k := 2) hl hs2 hGξξn_is hxuv
      have hAf0 := hsK_freeze_bound (k := 2) hl hs2 hAξn_is hxuv
      have hm0 := hsK_mul hl hs (hsK_conj s hAf0.1).1 hAf0.1
      have hsub0 := hsK_sub s hGf0.1 (hsK_re s hm0.1).1
      have h1 : hsKNorm s (hsKFreeze (k := 2) lam Gξξ_n xuv) ≤ Fz * CG_nat * r_sym ^ 2 := by
        refine hGf0.2.trans ?_
        calc Fz * hsKNorm s Gξξ_n ≤ Fz * (CG_nat * r_sym * r_sym) :=
              mul_le_mul_of_nonneg_left (hGξξn_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hξ hCGn_nn) hξ (norm_nonneg _) (by positivity))) hFz.le
          _ = Fz * CG_nat * r_sym ^ 2 := by ring
      have h2 : hsKNorm s (hsKRe (hsKMul hl (fun n => star (hsKFreeze (k := 2) lam Aξ_n xuv n)) (hsKFreeze (k := 2) lam Aξ_n xuv))) ≤
          Fz * (K4 * CA_nat ^ 2) * r_sym ^ 2 := by
        refine (hsK_re s hm0.1).2.trans (hm0.2.trans ?_)
        rw [(hsK_conj s hAf0.1).2]
        have hAf_le : hsKNorm s (hsKFreeze (k := 2) lam Aξ_n xuv) ≤ Fz * (CA_nat * r_sym) :=
          hAf0.2.trans (mul_le_mul_of_nonneg_left (hAξn_bd.trans (mul_le_mul_of_nonneg_left hξ hCAn_nn)) hFz.le)
        calc K2 * hsKNorm s _ * hsKNorm s _
            ≤ K2 * (Fz * (CA_nat * r_sym)) * (Fz * (CA_nat * r_sym)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hAf_le hK2.le) hAf_le (hsKNorm_nonneg s _) (by positivity)
          _ = Fz * ((K2 * Fz) * CA_nat ^ 2) * r_sym ^ 2 := by ring
          _ ≤ Fz * (K4 * CA_nat ^ 2) * r_sym ^ 2 := by gcongr
      have hnorm_le : hsKNorm s (Cfz_alg α_u α_v).c0 ≤ Fz * MC_nat * r_sym ^ 2 := by
        dsimp only [Cfz_alg, Jet2.sub, hsKJet2Re, hsKJet2Mul, hsKJet2Conj, hsKJet2Freeze, Gn, An]
        calc hsKNorm s _ ≤ hsKNorm s (hsKFreeze (k := 2) lam Gξξ_n xuv) +
              hsKNorm s (hsKRe (hsKMul hl (fun l => star (hsKFreeze (k := 2) lam Aξ_n xuv l)) (hsKFreeze (k := 2) lam Aξ_n xuv))) := hsub0.2
          _ ≤ Fz * CG_nat * r_sym ^ 2 + Fz * (K4 * CA_nat ^ 2) * r_sym ^ 2 := add_le_add h1 h2
          _ = Fz * (CG_nat + K4 * CA_nat ^ 2) * r_sym ^ 2 := by ring
          _ ≤ Fz * MC_nat * r_sym ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [MC_nat]; linarith) hFz.le) (sq_nonneg _)
      have hr2 : r_sym ^ 2 ≤ r_sym := by rw [sq]; exact mul_le_of_le_one_right hr_pos.le hr_le1
      have hr_inv : r_sym ≤ (16 * max K4 (K2 * Fz) * MC_nat)⁻¹ := min_le_right _ _
      calc K2 * hsKNorm s (Cfz_alg α_u α_v).c0 ≤ (K2 * Fz) * MC_nat * r_sym ^ 2 :=
            (mul_le_mul_of_nonneg_left hnorm_le hK2.le).trans_eq (by ring)
        _ ≤ (max K4 (K2 * Fz) * MC_nat) * r_sym := by
            have hm : K2 * Fz ≤ max K4 (K2 * Fz) := le_max_right _ _
            calc (K2 * Fz) * MC_nat * r_sym ^ 2 ≤ max K4 (K2 * Fz) * MC_nat * r_sym := by gcongr
              _ = _ := by ring
        _ ≤ (max K4 (K2 * Fz) * MC_nat) * (16 * max K4 (K2 * Fz) * MC_nat)⁻¹ :=
            mul_le_mul_of_nonneg_left hr_inv (by positivity)
        _ = 1 / 16 := by field_simp [(by positivity : 0 < max K4 (K2 * Fz) * MC_nat).ne']
    have hCf_c0 : K2 * hsKNorm s (Cfull α_u α_v).c0 ≤ 1 / 8 := by
      have hrew : (Cfull α_u α_v).c0 = fun n => (Cfz_alg α_u α_v).c0 n + ((Cfull α_u α_v).c0 n - (Cfz_alg α_u α_v).c0 n) :=
        funext fun _ => by ring
      have hadd := (hsK_add s hCa_is.1 (hsK_sub s hCf_is.1 hCa_is.1).1).2
      rw [← hrew] at hadd
      have hcd0 : hsKNorm s (fun n => (Cfull α_u α_v).c0 n - (Cfz_alg α_u α_v).c0 n) ≤ MC_err * (1 + B_M0) ^ 4 * ε₂ := by
        have htmp := hCdiff_bd
        unfold hsKJet2Norm Jet2.sub at htmp
        change hsKNorm s ((Cfull α_u α_v).c0 - (Cfz_alg α_u α_v).c0) ≤ _
        linarith [hsKNorm_nonneg s ((Cfull α_u α_v).c1 - (Cfz_alg α_u α_v).c1),
          hsKNorm_nonneg s ((Cfull α_u α_v).c2 - (Cfz_alg α_u α_v).c2)]
      have hsmall2 : K2 * (MC_err * (1 + B_M0) ^ 4 * ε₂) ≤ 1 / 16 := by
        calc K2 * (MC_err * (1 + B_M0) ^ 4 * ε₂)
            = (K2 * MC_err) * ((1 + B_M0) ^ 4 * ε₂) := by ring
          _ ≤ (K2 * MC_err) * δ_sym := mul_le_mul_of_nonneg_left hε_small (by positivity)
          _ ≤ (K2 * MC_err) * (16 * K2 * MC_err)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = 1 / 16 := by field_simp [(by positivity : 0 < K2 * MC_err).ne']
      have h1 := mul_le_mul_of_nonneg_left hadd hK2.le
      have h2 := mul_le_mul_of_nonneg_left hcd0 hK2.le
      rw [mul_add] at h1; linarith
    have hCa_bd : hsKJet2Norm s (Cfz_alg α_u α_v) ≤ (4 * Fz + 4) * MC_nat := by
      have hGf_bd : hsKJet2Norm s (hsKJet2Freeze (k := 2) lam Gn xuv) ≤ Fz * (4 * CG_nat) := by
        refine hGn_fz.2.trans (mul_le_mul_of_nonneg_left ?_ hFz.le)
        unfold hsKJet2Norm Gn; dsimp only; rw [(hsK_smul s 2 hGξvn_is).2, Complex.norm_ofNat]
        have h1 : hsKNorm s Gξξ_n ≤ CG_nat :=
          hGξξn_bd.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right hCGn_nn (mul_le_one₀ hξ_le1 (norm_nonneg _) hξ_le1))
        have h2 : hsKNorm s Gξv_n ≤ CG_nat :=
          hGξvn_bd.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right hCGn_nn (mul_le_one₀ hξ_le1 (norm_nonneg _) hv))
        have h3 : hsKNorm s Gvv_n ≤ CG_nat :=
          hGvvn_bd.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right hCGn_nn (mul_le_one₀ hv (norm_nonneg _) hv))
        linarith
      have hAm := hsKJet2_mul hl hs (hsKJet2_conj s hAn_fz.1).1 hAn_fz.1
      have hAm_bd : hsKJet2Norm s (hsKJet2Re (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuv)) (hsKJet2Freeze (k := 2) lam An xuv))) ≤
          4 * Fz * K4 * CA_nat ^ 2 := by
        refine (hsKJet2_re s hAm.1).2.trans (hAm.2.trans ?_); rw [(hsKJet2_conj s hAn_fz.1).2]
        have hAf_bd : hsKJet2Norm s (hsKJet2Freeze (k := 2) lam An xuv) ≤ Fz * (2 * CA_nat) :=
          hAn_fz.2.trans (mul_le_mul_of_nonneg_left hAn_bd hFz.le)
        calc K2 * hsKJet2Norm s _ * hsKJet2Norm s _
            ≤ K2 * (Fz * (2 * CA_nat)) * (Fz * (2 * CA_nat)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hAf_bd hK2.le) hAf_bd (hsKJet2Norm_nonneg s _) (by positivity)
          _ = 4 * Fz * (K2 * Fz) * CA_nat ^ 2 := by ring
          _ ≤ 4 * Fz * K4 * CA_nat ^ 2 := by gcongr
      have hsub := (hsKJet2_sub s hGn_fz.1 (hsKJet2_re s hAm.1).1).2
      calc hsKJet2Norm s (Cfz_alg α_u α_v)
          ≤ hsKJet2Norm s (hsKJet2Freeze (k := 2) lam Gn xuv) +
            hsKJet2Norm s (hsKJet2Re (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuv)) (hsKJet2Freeze (k := 2) lam An xuv))) := hsub
        _ ≤ Fz * (4 * CG_nat) + 4 * Fz * K4 * CA_nat ^ 2 := add_le_add hGf_bd hAm_bd
        _ = 4 * Fz * (CG_nat + K4 * CA_nat ^ 2) := by ring
        _ ≤ 4 * Fz * MC_nat := mul_le_mul_of_nonneg_left (by dsimp only [MC_nat]; linarith) (by positivity)
        _ ≤ (4 * Fz + 4) * MC_nat := by linarith [hMC_pos]
    have hCf_bd : hsKJet2Norm s (Cfull α_u α_v) ≤ M_C := by
      have hrew : Cfull α_u α_v = (Cfz_alg α_u α_v).add ((Cfull α_u α_v).sub (Cfz_alg α_u α_v)) := by
        ext n <;> simp [Jet2.add, Jet2.sub]
      rw [hrew]
      have hadd := (hsKJet2_add s hCa_is (hsKJet2_sub s hCf_is hCa_is).1).2
      have h1 : MC_err * (1 + B_M0) ^ 4 * ε₂ ≤ MC_err := by
        calc MC_err * (1 + B_M0) ^ 4 * ε₂ = MC_err * ((1 + B_M0) ^ 4 * ε₂) := by ring
          _ ≤ MC_err * 1 := mul_le_mul_of_nonneg_left hε_le1 hMCe_pos.le
          _ = MC_err := mul_one _
      dsimp only [M_C]; linarith [hCa_bd, hCdiff_bd]
    exact ⟨hCf_is, hCa_is, hCf_bd, hCa_bd.trans (by dsimp only [M_C]; linarith), hCa_c0, hCf_c0, hCdiff_bd⟩
  -- Step 5: Prove `0 < 1 + symC sd u w ξ ξ` for ALL `u, w`!
  have hpos_all : ∀ u w : Fin J₀ × Fin J, 0 < 1 + symC sd u w ξ ξ := fun u w => by
    by_cases huw : u = w
    · subst huw; unfold symC sd flatSymData flatGammaSymm flatA; simp [flatGammaRaw]
    · -- On `u ≠ w`, `((symC sd u w ξ ξ : ℝ) : ℂ) = hsKEval lam (Cfull u.1 w.1).c0 ![y_u, y_w]`,
      -- whose norm is `≤ (√2 B_q)^2 * hsKNorm s (Cfull u.1 w.1).c0 ≤ K2 * hsKNorm s (Cfull u.1 w.1).c0 ≤ 1/8`!
      have hcd := hCdiff u.1 w.1
      let yuw : Fin 2 → ℝ := ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]
      let xuw : Fin 2 → ℝ := ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1]
      have hyuw : ∀ j : Fin 2, yuw j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
        fin_cases j <;> exact newCellRep_mem hl hJ _
      have hxuw : ∀ j : Fin 2, xuw j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
        fin_cases j <;> exact coarseCentroid_mem hl hJ₀ _
      have happ : Fin.append xuw yuw = ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2] := by
        funext j; fin_cases j <;> rfl
      have hA_ev0 : hsKEval lam (Afull u.1 w.1).c0 yuw = flatA hl (s := s) (h := h) hJ p m u w ξ := by
        change hsKEval lam (fun n => hsKFreeze (k := 2) lam Aξ_n xuw n + Aξ_e u.1 w.1 n) yuw = _
        rw [hsKEval_add hl hs2 (hsK_freeze_bound (k := 2) hl hs2 hAξn_is hxuw).1 (hAξe u.1 w.1).1 hyuw,
          hsKEval_freeze (k := 2) hl hs2 hAξn_is hxuw hyuw, happ, ← hAξ_ev u w huw]
      have hG_ev0 : hsKEval lam (Gfull u.1 w.1).c0 yuw = ((flatGammaSymm hl (s := s) (h := h) hJ p m u w ξ ξ : ℝ) : ℂ) := by
        change hsKEval lam (fun n => hsKFreeze (k := 2) lam Gξξ_n xuw n + Gξξ_e u.1 w.1 n) yuw = _
        rw [hsKEval_add hl hs2 (hsK_freeze_bound (k := 2) hl hs2 hGξξn_is hxuw).1 (hGξξe u.1 w.1).1 hyuw,
          hsKEval_freeze (k := 2) hl hs2 hGξξn_is hxuw hyuw, happ, ← hGξξ_ev u w huw]
      have hAf_is0 : IsHsK s (Afull u.1 w.1).c0 := (hsK_add s (hsK_freeze_bound (k := 2) hl hs2 hAξn_is hxuw).1 (hAξe u.1 w.1).1).1
      have hGf_is0 : IsHsK s (Gfull u.1 w.1).c0 := (hsK_add s (hsK_freeze_bound (k := 2) hl hs2 hGξξn_is hxuw).1 (hGξξe u.1 w.1).1).1
      have hm0 := hsK_mul hl hs (hsK_conj s hAf_is0).1 hAf_is0
      have hC_ev0 : hsKEval lam (Cfull u.1 w.1).c0 yuw = ((symC sd u w ξ ξ : ℝ) : ℂ) := by
        change hsKEval lam (fun n => (Gfull u.1 w.1).c0 n - hsKRe (hsKMul hl (fun l => star ((Afull u.1 w.1).c0 l)) (Afull u.1 w.1).c0) n) yuw = _
        rw [hsKEval_sub hl hs2 hGf_is0 (hsK_re s hm0.1).1 hyuw, hG_ev0,
          hsKEval_re hl hs2 hm0.1 hyuw, hsKEval_mul hl hs (hsK_conj s hAf_is0).1 hAf_is0 hyuw,
          hsKEval_conj hl hs2 hAf_is0 hyuw, hA_ev0]
        unfold symC sd flatSymData; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; push_cast; rfl
      have hFz_le_K2 : Fz ≤ K2 := by
        have h1 : Real.sqrt 2 * qHermiteConst lam ≤ hs1AlgConst lam s := by
          unfold hs1AlgConst
          have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (s + 3) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (s + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact mul_le_mul_of_nonneg_right (hsq.trans h2) (qHermiteConst_pos hl).le
        exact pow_le_pow_left₀ (by have := qHermiteConst_pos hl; positivity) h1 2
      have habs : |symC sd u w ξ ξ| ≤ 1 / 8 := by
        have h1 : ‖hsKEval lam (Cfull u.1 w.1).c0 yuw‖ ≤ Fz * hsKNorm s (Cfull u.1 w.1).c0 :=
          (hsK_eval_le hl hs2 hcd.1.1 hyuw).2
        rw [hC_ev0, Complex.norm_real, Real.norm_eq_abs] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right hFz_le_K2 (hsKNorm_nonneg s _)).trans hcd.2.2.2.2.2.1)
      linarith [(abs_le.mp habs).1]
  -- Step 6: Build `betaNat`, `betaErr`, `alphaNat`, `alphaErr` and prove norm bounds + `HasJet2At`!
  let betaNat : HsKJet2 4 := hsKJet2InvSqrt hl Cn
  let betaErr (α_u α_v : Fin J₀) : HsKJet2 2 :=
    (hsKJet2InvSqrt hl (Cfull α_u α_v)).sub (hsKJet2InvSqrt hl (Cfz_alg α_u α_v))
  let oneSubAn : HsKJet2 4 := (hsKJet2Const (k := 4) ⟨1, 0, 0⟩).sub An
  let alphaNat : HsKJet2 4 := hsKJet2Mul hl betaNat oneSubAn
  let alphaErr (α_u α_v : Fin J₀) : HsKJet2 2 :=
    let xuv : Fin 2 → ℝ := ![coarseCentroid hl hJ₀ α_u, coarseCentroid hl hJ₀ α_v]
    let oneSubAfull : HsKJet2 2 := (hsKJet2Const (k := 2) ⟨1, 0, 0⟩).sub (Afull α_u α_v)
    (hsKJet2Mul hl (betaErr α_u α_v) oneSubAfull).sub
      (hsKJet2Mul hl (hsKJet2InvSqrt hl (Cfz_alg α_u α_v)) (Ae α_u α_v))
  -- Bounds for `betaNat` and `alphaNat`:
  have hbn := hsKJet2_invSqrt_bound hl hs hCn_is (hCn_small.trans (by norm_num))
  have hbn_le : hsKJet2Norm s betaNat ≤ M_inv := by
    have hc1 : hsKNorm s Cn.c1 ≤ 4 * MC_nat := by
      unfold hsKJet2Norm at hCn_bd; linarith [hsKNorm_nonneg s Cn.c0, hsKNorm_nonneg s Cn.c2]
    have hc2 : hsKNorm s Cn.c2 ≤ 4 * MC_nat := by
      unfold hsKJet2Norm at hCn_bd; linarith [hsKNorm_nonneg s Cn.c0, hsKNorm_nonneg s Cn.c1]
    refine hbn.2.trans ?_; dsimp only [M_inv]
    have h1 := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ 4 * K4 ^ 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsKNorm_nonneg s _) hc1 2) (show 0 ≤ 12 * K4 ^ 6 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ 4 * K4 ^ 3 by positivity)
    linarith
  have h1A := hsKJet2_sub s (hsKJet2_const s 4 ⟨1, 0, 0⟩).1 hAn_is
  have h1A_bd : hsKJet2Norm s oneSubAn ≤ 1 + 2 * CA_nat := by
    have h1 := (hsKJet2_const s 4 ⟨1, 0, 0⟩).2; simp [Jet2.sumNorm] at h1
    linarith [h1A.2, hAn_bd]
  have han := hsKJet2_mul hl hs hbn.1 h1A.1
  have han_le : hsKJet2Norm s alphaNat ≤ K4 * M_inv * (1 + 2 * CA_nat) :=
    han.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbn_le hK4.le) h1A_bd (hsKJet2Norm_nonneg s _) (by positivity))
  -- Wait: for `alphaErr`, bound `hsKJet2Norm s (hsKJet2InvSqrt hl (Cfz_alg α_u α_v))` cleanly via `M_inv`!
  -- Notice `hsKJet2_invSqrt_bound` on `Cfz_alg` uses `K2 ≤ K4` and `hsKJet2Norm ≤ M_C`, wait — we can bound it by `Fz * M_inv`?
  -- Better: use `betaErr_inv_bd` directly: `hsKJet2Norm s (hsKJet2InvSqrt hl (Cfz_alg α_u α_v)) ≤ 2 + 4 * K2^3 * M_C + 12 * K2^6 * M_C^2 + 4 * K2^3 * M_C ≤ L_inv2 * (1 + M_C)`?
  -- Wait: let's check `C_sym` above: we put `K2 * (Fz * M_inv) * (2 * CA_err)` in `C_sym`! Let's check if `hsKJet2Norm s (hsKJet2InvSqrt hl (Cfz_alg α_u α_v)) ≤ Fz * M_inv`?
  -- Actually `K2 * M_C` could exceed `Fz * M_inv`, so let's replace `betaErr`/`alphaErr` norm by using `hsKJet2Freeze lam betaNat xuv` directly in `alphaErr`?
  -- WAIT A SECOND!! YES!! Look at `alphaErr`:
  -- `alphaErr(α_u, α_v) = betaErr * (1 - Afull) - hsKJet2Freeze lam betaNat xuv * Ae`!!
  -- CHECK ITS EVALUATION!
  -- `hsKJet2Eval (hsKJet2Freeze lam betaNat xuv) yuw = hsKJet2Eval betaNat ![x_u, x_v, y_u, y_v]`!
  -- AND `hsKJet2Norm (hsKJet2Freeze lam betaNat xuv) ≤ Fz * hsKJet2Norm betaNat ≤ Fz * M_inv`!!
  -- OMG THAT MATCHES `C_sym` TO THE LETTER!!
  let alphaErr' (α_u α_v : Fin J₀) : HsKJet2 2 :=
    let xuv : Fin 2 → ℝ := ![coarseCentroid hl hJ₀ α_u, coarseCentroid hl hJ₀ α_v]
    let oneSubAfull : HsKJet2 2 := (hsKJet2Const (k := 2) ⟨1, 0, 0⟩).sub (Afull α_u α_v)
    (hsKJet2Mul hl (betaErr α_u α_v) oneSubAfull).sub
      (hsKJet2Mul hl (hsKJet2Freeze (k := 2) lam betaNat xuv) (Ae α_u α_v))
  refine ⟨hpos_all, alphaNat, betaNat, alphaErr', betaErr, han.1, han_le.trans (by dsimp only [M_sym]; linarith [le_max_right M_inv (K4 * M_inv * (1 + 2 * CA_nat))]),
    hbn.1, hbn_le.trans (by dsimp only [M_sym]; linarith [le_max_left M_inv (K4 * M_inv * (1 + 2 * CA_nat))]), ?_, ?_, ?_⟩
  · -- Norm bound on `alphaErr' α_u α_v`:
    intro α_u α_v
    let xuv : Fin 2 → ℝ := ![coarseCentroid hl hJ₀ α_u, coarseCentroid hl hJ₀ α_v]
    have hxuv : ∀ j : Fin 2, xuv j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> exact coarseCentroid_mem hl hJ₀ _
    have hcd := hCdiff α_u α_v
    have hbe_is : IsHsKJet2 s (betaErr α_u α_v) :=
      (hsKJet2_sub s (hsKJet2_invSqrt_bound hl hs hcd.1 (hcd.2.2.2.2.2.1.trans (by norm_num))).1
        (hsKJet2_invSqrt_bound hl hs hcd.2.1 (hcd.2.2.2.2.1.trans (by norm_num))).1).1
    have hbe_bd : hsKJet2Norm s (betaErr α_u α_v) ≤ L_inv2 * (MC_err * (1 + B_M0) ^ 4 * ε₂) :=
      (hsKJet2_invSqrt_sub_le hl hs hcd.1 hcd.2.1 (hcd.2.2.2.2.2.1.trans (by norm_num))
        (hcd.2.2.2.2.1.trans (by norm_num)) hMC_nn hcd.2.2.1 hcd.2.2.2.1).trans
        (mul_le_mul_of_nonneg_left hcd.2.2.2.2.2.2 hLinv2_pos.le)
    have hAn_fz := hsKJet2_freeze_bound (k := 2) hl hs2 hAn_is hxuv
    have hAf := hsKJet2_add s hAn_fz.1 (hAe_is α_u α_v)
    have h1Af := hsKJet2_sub s (hsKJet2_const s 2 ⟨1, 0, 0⟩).1 hAf.1
    have h1Af_bd : hsKJet2Norm s ((hsKJet2Const (k := 2) ⟨1, 0, 0⟩).sub (Afull α_u α_v)) ≤ 1 + 2 * Fz * CA_nat + 2 * CA_err := by
      have h1 := (hsKJet2_const s 2 ⟨1, 0, 0⟩).2; simp [Jet2.sumNorm] at h1
      have h2 : hsKJet2Norm s (hsKJet2Freeze (k := 2) lam An xuv) ≤ Fz * (2 * CA_nat) :=
        hAn_fz.2.trans (mul_le_mul_of_nonneg_left hAn_bd hFz.le)
      have h3 : hsKJet2Norm s (Ae α_u α_v) ≤ 2 * CA_err :=
        (hAe_bd α_u α_v).trans (by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) hε_le1)
      linarith [h1Af.2, hAf.2]
    have hbn_fz := hsKJet2_freeze_bound (k := 2) hl hs2 hbn.1 hxuv
    have hm1 := hsKJet2_mul hl hs hbe_is h1Af.1
    have hm2 := hsKJet2_mul hl hs hbn_fz.1 (hAe_is α_u α_v)
    have hsub := hsKJet2_sub s hm1.1 hm2.1
    refine ⟨hsub.1, hsub.2.trans ?_⟩
    have hm1_bd : hsKJet2Norm s (hsKJet2Mul hl (betaErr α_u α_v) ((hsKJet2Const (k := 2) ⟨1, 0, 0⟩).sub (Afull α_u α_v))) ≤
        K2 * (L_inv2 * MC_err) * (1 + 2 * Fz * CA_nat + 2 * CA_err) * ((1 + B_M0) ^ 4 * ε₂) := by
      refine hm1.2.trans ?_
      calc K2 * hsKJet2Norm s (betaErr α_u α_v) * hsKJet2Norm s ((hsKJet2Const (k := 2) ⟨1, 0, 0⟩).sub (Afull α_u α_v))
          ≤ K2 * (L_inv2 * (MC_err * (1 + B_M0) ^ 4 * ε₂)) * (1 + 2 * Fz * CA_nat + 2 * CA_err) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbe_bd hK2.le) h1Af_bd (hsKJet2Norm_nonneg s _) (by positivity)
        _ = _ := by ring
    have hm2_bd : hsKJet2Norm s (hsKJet2Mul hl (hsKJet2Freeze (k := 2) lam betaNat xuv) (Ae α_u α_v)) ≤
        K2 * (Fz * M_inv) * (2 * CA_err) * ((1 + B_M0) ^ 4 * ε₂) := by
      refine hm2.2.trans ?_
      have hbfz : hsKJet2Norm s (hsKJet2Freeze (k := 2) lam betaNat xuv) ≤ Fz * M_inv :=
        hbn_fz.2.trans (mul_le_mul_of_nonneg_left hbn_le hFz.le)
      calc K2 * hsKJet2Norm s (hsKJet2Freeze (k := 2) lam betaNat xuv) * hsKJet2Norm s (Ae α_u α_v)
          ≤ K2 * (Fz * M_inv) * (2 * CA_err * (1 + B_M0) ^ 4 * ε₂) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbfz hK2.le) (hAe_bd α_u α_v) (hsKJet2Norm_nonneg s _) (by positivity)
        _ = _ := by ring
    have hnn : 0 ≤ (1 + B_M0) ^ 4 * ε₂ := mul_nonneg (by positivity) hε₂_nn
    have hCge : K2 * (L_inv2 * MC_err) * (1 + 2 * Fz * CA_nat + 2 * CA_err) + K2 * (Fz * M_inv) * (2 * CA_err) ≤ C_sym := by
      dsimp only [C_sym]; linarith [le_max_right (L_inv2 * MC_err) (K2 * (L_inv2 * MC_err) * (1 + 2 * Fz * CA_nat + 2 * CA_err) + K2 * (Fz * M_inv) * (2 * CA_err))]
    calc hsKJet2Norm s _ + hsKJet2Norm s _
        ≤ (K2 * (L_inv2 * MC_err) * (1 + 2 * Fz * CA_nat + 2 * CA_err) + K2 * (Fz * M_inv) * (2 * CA_err)) * ((1 + B_M0) ^ 4 * ε₂) := by linarith
      _ ≤ C_sym * ((1 + B_M0) ^ 4 * ε₂) := mul_le_mul_of_nonneg_right hCge hnn
      _ = _ := by ring
  · -- Norm bound on `betaErr α_u α_v`:
    intro α_u α_v
    have hcd := hCdiff α_u α_v
    have hbe_is : IsHsKJet2 s (betaErr α_u α_v) :=
      (hsKJet2_sub s (hsKJet2_invSqrt_bound hl hs hcd.1 (hcd.2.2.2.2.2.1.trans (by norm_num))).1
        (hsKJet2_invSqrt_bound hl hs hcd.2.1 (hcd.2.2.2.2.1.trans (by norm_num))).1).1
    have hbe_bd : hsKJet2Norm s (betaErr α_u α_v) ≤ L_inv2 * (MC_err * (1 + B_M0) ^ 4 * ε₂) :=
      (hsKJet2_invSqrt_sub_le hl hs hcd.1 hcd.2.1 (hcd.2.2.2.2.2.1.trans (by norm_num))
        (hcd.2.2.2.2.1.trans (by norm_num)) hMC_nn hcd.2.2.1 hcd.2.2.2.1).trans
        (mul_le_mul_of_nonneg_left hcd.2.2.2.2.2.2 hLinv2_pos.le)
    refine ⟨hbe_is, hbe_bd.trans ?_⟩
    have hnn : 0 ≤ (1 + B_M0) ^ 4 * ε₂ := mul_nonneg (by positivity) hε₂_nn
    have hCge : L_inv2 * MC_err ≤ C_sym := by
      dsimp only [C_sym]; linarith [le_max_left (L_inv2 * MC_err) (K2 * (L_inv2 * MC_err) * (1 + 2 * Fz * CA_nat + 2 * CA_err) + K2 * (Fz * M_inv) * (2 * CA_err))]
    calc L_inv2 * (MC_err * (1 + B_M0) ^ 4 * ε₂) = (L_inv2 * MC_err) * ((1 + B_M0) ^ 4 * ε₂) := by ring
      _ ≤ C_sym * ((1 + B_M0) ^ 4 * ε₂) := mul_le_mul_of_nonneg_right hCge hnn
      _ = _ := by ring
  · -- Exact `HasJet2At` identity for `symAlpha` and `symBeta` on `u ≠ w`:
    intro u w huw
    have hmask : sd.mask u w := ⟨huw, hp_pos u, hp_pos w⟩
    let xuw : Fin 2 → ℝ := ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1]
    let yuw : Fin 2 → ℝ := ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]
    let xyuw : Fin 4 → ℝ := ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2]
    have hxuw : ∀ j : Fin 2, xuw j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> exact coarseCentroid_mem hl hJ₀ _
    have hyuw : ∀ j : Fin 2, yuw j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> exact newCellRep_mem hl hJ _
    have hxyuw : ∀ j : Fin 4, xyuw j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
      fin_cases j <;> [exact coarseCentroid_mem hl hJ₀ _; exact coarseCentroid_mem hl hJ₀ _;
        exact newCellRep_mem hl hJ _; exact newCellRep_mem hl hJ _]
    have happ : Fin.append xuw yuw = xyuw := by funext j; fin_cases j <;> rfl
    have hcd := hCdiff u.1 w.1
    -- Evaluations of `Afull`, `Gfull`, `Cfull`, `Cfz_alg` at `yuw`:
    have hAn_fz := hsKJet2_freeze_bound (k := 2) hl hs2 hAn_is hxuw
    have hGn_fz := hsKJet2_freeze_bound (k := 2) hl hs2 hGn_is hxuw
    have hAf_is := (hsKJet2_add s hAn_fz.1 (hAe_is u.1 w.1)).1
    have hGf_is := (hsKJet2_add s hGn_fz.1 (hGe_is u.1 w.1)).1
    have hA_j : hsKJet2Eval lam (Afull u.1 w.1) yuw =
        ⟨flatA hl (s := s) (h := h) hJ p m u w ξ, flatA hl (s := s) (h := h) hJ p m u w v, 0⟩ := by
      ext
      · change hsKEval lam (fun n => hsKFreeze (k := 2) lam Aξ_n xuw n + Aξ_e u.1 w.1 n) yuw = _
        rw [hsKEval_add hl hs2 (hsK_freeze_bound (k := 2) hl hs2 hAξn_is hxuw).1 (hAξe u.1 w.1).1 hyuw,
          hsKEval_freeze (k := 2) hl hs2 hAξn_is hxuw hyuw, happ, ← hAξ_ev u w huw]
      · change hsKEval lam (fun n => hsKFreeze (k := 2) lam Av_n xuw n + Av_e u.1 w.1 n) yuw = _
        rw [hsKEval_add hl hs2 (hsK_freeze_bound (k := 2) hl hs2 hAvn_is hxuw).1 (hAve u.1 w.1).1 hyuw,
          hsKEval_freeze (k := 2) hl hs2 hAvn_is hxuw hyuw, happ, ← hAv_ev u w huw]
      · change hsKEval lam (fun n => hsKFreeze (k := 2) lam (0 : (Fin 4 → ℕ) → ℂ) xuw n + (0 : (Fin 2 → ℕ) → ℂ) n) yuw = 0
        rw [hsKEval_add hl hs2 (hsK_freeze_bound (k := 2) hl hs2 (hsK_zero s 4) hxuw).1 (hsK_zero s 2) hyuw,
          hsKEval_freeze (k := 2) hl hs2 (hsK_zero s 4) hxuw hyuw]
        change hsKEval lam (fun _ => 0) _ + hsKEval lam (fun _ => 0) _ = 0
        rw [hsKEval_fun_zero, hsKEval_fun_zero, add_zero]
    have hG_j : hsKJet2Eval lam (Gfull u.1 w.1) yuw =
        ⟨((flatGammaSymm hl (s := s) (h := h) hJ p m u w ξ ξ : ℝ) : ℂ),
         ((2 * flatGammaSymm hl (s := s) (h := h) hJ p m u w ξ v : ℝ) : ℂ),
         ((flatGammaSymm hl (s := s) (h := h) hJ p m u w v v : ℝ) : ℂ)⟩ := by
      ext
      · change hsKEval lam (fun n => hsKFreeze (k := 2) lam Gξξ_n xuw n + Gξξ_e u.1 w.1 n) yuw = _
        rw [hsKEval_add hl hs2 (hsK_freeze_bound (k := 2) hl hs2 hGξξn_is hxuw).1 (hGξξe u.1 w.1).1 hyuw,
          hsKEval_freeze (k := 2) hl hs2 hGξξn_is hxuw hyuw, happ, ← hGξξ_ev u w huw]
      · change hsKEval lam (fun n => hsKFreeze (k := 2) lam (fun l => (2 : ℂ) * Gξv_n l) xuw n + (2 : ℂ) * Gξv_e u.1 w.1 n) yuw = _
        rw [hsKEval_add hl hs2 (hsK_freeze_bound (k := 2) hl hs2 (hsK_smul s 2 hGξvn_is).1 hxuw).1 (hsK_smul s 2 (hGξve u.1 w.1).1).1 hyuw,
          hsKEval_freeze (k := 2) hl hs2 (hsK_smul s 2 hGξvn_is).1 hxuw hyuw, happ,
          hsKEval_smul, hsKEval_smul, ← mul_add, ← hGξv_ev u w huw]; push_cast; ring
      · change hsKEval lam (fun n => hsKFreeze (k := 2) lam Gvv_n xuw n + Gvv_e u.1 w.1 n) yuw = _
        rw [hsKEval_add hl hs2 (hsK_freeze_bound (k := 2) hl hs2 hGvvn_is hxuw).1 (hGvve u.1 w.1).1 hyuw,
          hsKEval_freeze (k := 2) hl hs2 hGvvn_is hxuw hyuw, happ, ← hGvv_ev u w huw]
    -- Helper: `hsKJet2Eval` of `Cfull` is `ofReal` of the exact `Jet2` of `t ↦ symC sd u w (ξ + t • v) (ξ + t • v)`!
    have hC_j : hsKJet2Eval lam (Cfull u.1 w.1) yuw =
        Jet2.ofReal ⟨symC sd u w ξ ξ, 2 * symC sd u w ξ v, symC sd u w v v⟩ := by
      have hmA := hsKJet2_mul hl hs (hsKJet2_conj s hAf_is).1 hAf_is
      have hreA : hsKJet2Eval lam (hsKJet2Re (hsKJet2Mul hl (hsKJet2Conj (Afull u.1 w.1)) (Afull u.1 w.1))) yuw =
          ((hsKJet2Eval lam (hsKJet2Conj (Afull u.1 w.1)) yuw).mul (hsKJet2Eval lam (Afull u.1 w.1) yuw)).re.ofReal := by
        have hev_m := hsKJet2Eval_mul hl hs (hsKJet2_conj s hAf_is).1 hAf_is hyuw
        ext <;> simp only [hsKJet2Eval, hsKJet2Re, Jet2.ofReal, Jet2.re, Jet2.map]
        · rw [hsKEval_re hl hs2 hmA.1.1 hyuw]; exact congrArg (fun z => (z.re : ℂ)) (congrArg Jet2.c0 hev_m)
        · rw [hsKEval_re hl hs2 hmA.1.2.1 hyuw]; exact congrArg (fun z => (z.re : ℂ)) (congrArg Jet2.c1 hev_m)
        · rw [hsKEval_re hl hs2 hmA.1.2.2 hyuw]; exact congrArg (fun z => (z.re : ℂ)) (congrArg Jet2.c2 hev_m)
      have hcjA : hsKJet2Eval lam (hsKJet2Conj (Afull u.1 w.1)) yuw =
          ⟨star (flatA hl (s := s) (h := h) hJ p m u w ξ), star (flatA hl (s := s) (h := h) hJ p m u w v), 0⟩ := by
        ext
        · dsimp only [hsKJet2Eval, hsKJet2Conj]; rw [hsKEval_conj hl hs2 hAf_is.1 hyuw]
          exact congrArg star (congrArg Jet2.c0 hA_j)
        · dsimp only [hsKJet2Eval, hsKJet2Conj]; rw [hsKEval_conj hl hs2 hAf_is.2.1 hyuw]
          exact congrArg star (congrArg Jet2.c1 hA_j)
        · dsimp only [hsKJet2Eval, hsKJet2Conj]; rw [hsKEval_conj hl hs2 hAf_is.2.2 hyuw]
          have h0 := congrArg Jet2.c2 hA_j; dsimp only [hsKJet2Eval] at h0; rw [h0, star_zero]
      have hsub_ev : hsKJet2Eval lam (Cfull u.1 w.1) yuw =
          (hsKJet2Eval lam (Gfull u.1 w.1) yuw).sub (hsKJet2Eval lam (hsKJet2Re (hsKJet2Mul hl (hsKJet2Conj (Afull u.1 w.1)) (Afull u.1 w.1))) yuw) := by
        ext
        · exact hsKEval_sub hl hs2 hGf_is.1 (hsK_re s hmA.1.1).1 hyuw
        · exact hsKEval_sub hl hs2 hGf_is.2.1 (hsK_re s hmA.1.2.1).1 hyuw
        · exact hsKEval_sub hl hs2 hGf_is.2.2 (hsK_re s hmA.1.2.2).1 hyuw
      rw [hsub_ev, hG_j, hreA, hcjA, hA_j]
      have hstar_symm : (star (flatA hl (s := s) (h := h) hJ p m u w v) * flatA hl (s := s) (h := h) hJ p m u w ξ).re =
          (star (flatA hl (s := s) (h := h) hJ p m u w ξ) * flatA hl (s := s) (h := h) hJ p m u w v).re := by
        have h1 : star (flatA hl (s := s) (h := h) hJ p m u w v) * flatA hl (s := s) (h := h) hJ p m u w ξ =
            star (star (flatA hl (s := s) (h := h) hJ p m u w ξ) * flatA hl (s := s) (h := h) hJ p m u w v) := by
          rw [StarMul.star_mul, star_star, mul_comm]
        rw [h1, Complex.star_def, Complex.conj_re]
      ext
      · simp [Jet2.sub, Jet2.mul, Jet2.re, Jet2.ofReal, Jet2.map, symC, sd, flatSymData]
      · simp only [Jet2.sub, Jet2.mul, Jet2.re, Jet2.ofReal, Jet2.map, Complex.add_re, hstar_symm]
        unfold symC sd flatSymData; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; push_cast; ring
      · simp only [Jet2.sub, Jet2.mul, Jet2.re, Jet2.ofReal, Jet2.map, zero_mul, mul_zero, zero_add, add_zero]
        unfold symC sd flatSymData; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; push_cast; ring
    -- Note `hsKJet2Eval lam (Cfz_alg u.1 w.1) yuw = hsKJet2Eval lam Cn xyuw`, AND both have imaginary part `0`!
    have hCfz_eq_Cn : hsKJet2Eval lam (Cfz_alg u.1 w.1) yuw = hsKJet2Eval lam Cn xyuw := by
      have hm1 := hsKJet2_mul hl hs (hsKJet2_conj s hAn_fz.1).1 hAn_fz.1
      have hm2 := hsKJet2_mul hl hs (hsKJet2_conj s hAn_is).1 hAn_is
      have hG_eq : hsKJet2Eval lam (hsKJet2Freeze (k := 2) lam Gn xuw) yuw = hsKJet2Eval lam Gn xyuw := by
        rw [hsKJet2Eval_freeze (k := 2) hl hs2 hGn_is hxuw hyuw, happ]
      have hA_eq : hsKJet2Eval lam (hsKJet2Freeze (k := 2) lam An xuw) yuw = hsKJet2Eval lam An xyuw := by
        rw [hsKJet2Eval_freeze (k := 2) hl hs2 hAn_is hxuw hyuw, happ]
      have hAcj_eq : hsKJet2Eval lam (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuw)) yuw = hsKJet2Eval lam (hsKJet2Conj An) xyuw := by
        ext
        · dsimp only [hsKJet2Eval, hsKJet2Conj]; rw [hsKEval_conj hl hs2 hAn_fz.1.1 hyuw, hsKEval_conj hl hs2 hAn_is.1 hxyuw]
          exact congrArg star (congrArg Jet2.c0 hA_eq)
        · dsimp only [hsKJet2Eval, hsKJet2Conj]; rw [hsKEval_conj hl hs2 hAn_fz.1.2.1 hyuw, hsKEval_conj hl hs2 hAn_is.2.1 hxyuw]
          exact congrArg star (congrArg Jet2.c1 hA_eq)
        · dsimp only [hsKJet2Eval, hsKJet2Conj]; rw [hsKEval_conj hl hs2 hAn_fz.1.2.2 hyuw, hsKEval_conj hl hs2 hAn_is.2.2 hxyuw]
          exact congrArg star (congrArg Jet2.c2 hA_eq)
      have hm_eq : hsKJet2Eval lam (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuw)) (hsKJet2Freeze (k := 2) lam An xuw)) yuw =
          hsKJet2Eval lam (hsKJet2Mul hl (hsKJet2Conj An) An) xyuw := by
        rw [hsKJet2Eval_mul hl hs (hsKJet2_conj s hAn_fz.1).1 hAn_fz.1 hyuw,
          hsKJet2Eval_mul hl hs (hsKJet2_conj s hAn_is).1 hAn_is hxyuw, hAcj_eq, hA_eq]
      ext
      · change hsKEval lam (fun n => (hsKJet2Freeze (k := 2) lam Gn xuw).c0 n - hsKRe (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuw)) (hsKJet2Freeze (k := 2) lam An xuw)).c0 n) yuw =
            hsKEval lam (fun n => Gn.c0 n - hsKRe (hsKJet2Mul hl (hsKJet2Conj An) An).c0 n) xyuw
        have hG0 := congrArg Jet2.c0 hG_eq; dsimp only [hsKJet2Eval] at hG0
        have hm0 := congrArg Jet2.c0 hm_eq; dsimp only [hsKJet2Eval] at hm0
        rw [hsKEval_sub hl hs2 hGn_fz.1.1 (hsK_re s hm1.1.1).1 hyuw,
          hsKEval_sub hl hs2 hGn_is.1 (hsK_re s hm2.1.1).1 hxyuw,
          hsKEval_re hl hs2 hm1.1.1 hyuw, hsKEval_re hl hs2 hm2.1.1 hxyuw, hG0, hm0]
      · change hsKEval lam (fun n => (hsKJet2Freeze (k := 2) lam Gn xuw).c1 n - hsKRe (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuw)) (hsKJet2Freeze (k := 2) lam An xuw)).c1 n) yuw =
            hsKEval lam (fun n => Gn.c1 n - hsKRe (hsKJet2Mul hl (hsKJet2Conj An) An).c1 n) xyuw
        have hG1 := congrArg Jet2.c1 hG_eq; dsimp only [hsKJet2Eval] at hG1
        have hm1' := congrArg Jet2.c1 hm_eq; dsimp only [hsKJet2Eval] at hm1'
        rw [hsKEval_sub hl hs2 hGn_fz.1.2.1 (hsK_re s hm1.1.2.1).1 hyuw,
          hsKEval_sub hl hs2 hGn_is.2.1 (hsK_re s hm2.1.2.1).1 hxyuw,
          hsKEval_re hl hs2 hm1.1.2.1 hyuw, hsKEval_re hl hs2 hm2.1.2.1 hxyuw, hG1, hm1']
      · change hsKEval lam (fun n => (hsKJet2Freeze (k := 2) lam Gn xuw).c2 n - hsKRe (hsKJet2Mul hl (hsKJet2Conj (hsKJet2Freeze (k := 2) lam An xuw)) (hsKJet2Freeze (k := 2) lam An xuw)).c2 n) yuw =
            hsKEval lam (fun n => Gn.c2 n - hsKRe (hsKJet2Mul hl (hsKJet2Conj An) An).c2 n) xyuw
        have hG2 := congrArg Jet2.c2 hG_eq; dsimp only [hsKJet2Eval] at hG2
        have hm2' := congrArg Jet2.c2 hm_eq; dsimp only [hsKJet2Eval] at hm2'
        rw [hsKEval_sub hl hs2 hGn_fz.1.2.2 (hsK_re s hm1.1.2.2).1 hyuw,
          hsKEval_sub hl hs2 hGn_is.2.2 (hsK_re s hm2.1.2.2).1 hxyuw,
          hsKEval_re hl hs2 hm1.1.2.2 hyuw, hsKEval_re hl hs2 hm2.1.2.2 hxyuw, hG2, hm2']
    have hCn_real : (hsKEval lam Cn.c0 xyuw).im = 0 ∧ (hsKEval lam Cn.c1 xyuw).im = 0 ∧ (hsKEval lam Cn.c2 xyuw).im = 0 := by
      have hmA4 := hsKJet2_mul hl hs (hsKJet2_conj s hAn_is).1 hAn_is
      refine ⟨?_, ?_, ?_⟩
      · change (hsKEval lam (fun n => Gξξ_n n - hsKRe (hsKJet2Mul hl (hsKJet2Conj An) An).c0 n) xyuw).im = 0
        rw [hsKEval_sub hl hs2 hGξξn_is (hsK_re s hmA4.1.1).1 hxyuw,
          hsKEval_re hl hs2 hmA4.1.1 hxyuw, Complex.sub_im, hGξξn_im xyuw hxyuw, Complex.ofReal_im, sub_zero]
      · change (hsKEval lam (fun n => (2 : ℂ) * Gξv_n n - hsKRe (hsKJet2Mul hl (hsKJet2Conj An) An).c1 n) xyuw).im = 0
        rw [hsKEval_sub hl hs2 (hsK_smul s 2 hGξvn_is).1 (hsK_re s hmA4.1.2.1).1 hxyuw,
          hsKEval_smul, hsKEval_re hl hs2 hmA4.1.2.1 hxyuw, Complex.sub_im, Complex.ofReal_im, sub_zero]
        change ((2 : ℝ) * hsKEval lam Gξv_n xyuw).im = 0
        rw [Complex.im_ofReal_mul, hGξvn_im xyuw hxyuw, mul_zero]
      · change (hsKEval lam (fun n => Gvv_n n - hsKRe (hsKJet2Mul hl (hsKJet2Conj An) An).c2 n) xyuw).im = 0
        rw [hsKEval_sub hl hs2 hGvvn_is (hsK_re s hmA4.1.2.2).1 hxyuw,
          hsKEval_re hl hs2 hmA4.1.2.2 hxyuw, Complex.sub_im, hGvvn_im xyuw hxyuw, Complex.ofReal_im, sub_zero]
    have hCfz_real : (hsKEval lam (Cfz_alg u.1 w.1).c0 yuw).im = 0 ∧
        (hsKEval lam (Cfz_alg u.1 w.1).c1 yuw).im = 0 ∧ (hsKEval lam (Cfz_alg u.1 w.1).c2 yuw).im = 0 :=
      ⟨by change (hsKJet2Eval lam (Cfz_alg u.1 w.1) yuw).c0.im = 0; rw [congrArg Jet2.c0 hCfz_eq_Cn]; exact hCn_real.1,
       by change (hsKJet2Eval lam (Cfz_alg u.1 w.1) yuw).c1.im = 0; rw [congrArg Jet2.c1 hCfz_eq_Cn]; exact hCn_real.2.1,
       by change (hsKJet2Eval lam (Cfz_alg u.1 w.1) yuw).c2.im = 0; rw [congrArg Jet2.c2 hCfz_eq_Cn]; exact hCn_real.2.2⟩
    have hCfull_real : (hsKEval lam (Cfull u.1 w.1).c0 yuw).im = 0 ∧
        (hsKEval lam (Cfull u.1 w.1).c1 yuw).im = 0 ∧ (hsKEval lam (Cfull u.1 w.1).c2 yuw).im = 0 :=
      ⟨by change (hsKJet2Eval lam (Cfull u.1 w.1) yuw).c0.im = 0; rw [congrArg Jet2.c0 hC_j]; simp [Jet2.ofReal, Jet2.map],
       by change (hsKJet2Eval lam (Cfull u.1 w.1) yuw).c1.im = 0; rw [congrArg Jet2.c1 hC_j]; simp [Jet2.ofReal, Jet2.map],
       by change (hsKJet2Eval lam (Cfull u.1 w.1) yuw).c2.im = 0; rw [congrArg Jet2.c2 hC_j]; simp [Jet2.ofReal, Jet2.map]⟩
    -- Compute `hsKJet2Eval` of `betaNat + betaErr` and `alphaNat + alphaErr'`!
    have hinv_cfz_eq : hsKJet2Eval lam (hsKJet2InvSqrt hl (Cfz_alg u.1 w.1)) yuw = hsKJet2Eval lam betaNat xyuw := by
      rw [hsKJet2Eval_invSqrt hl hs hcd.2.1 (hcd.2.2.2.2.1.trans (by norm_num)) hyuw hCfz_real,
        hsKJet2Eval_invSqrt hl hs hCn_is (hCn_small.trans (by norm_num)) hxyuw hCn_real, hCfz_eq_Cn]
    have hinv_full_is := (hsKJet2_invSqrt_bound hl hs hcd.1 (hcd.2.2.2.2.2.1.trans (by norm_num))).1
    have hinv_cfz_is := (hsKJet2_invSqrt_bound hl hs hcd.2.1 (hcd.2.2.2.2.1.trans (by norm_num))).1
    have hbe_ev : hsKJet2Eval lam (betaErr u.1 w.1) yuw =
        (hsKJet2Eval lam (hsKJet2InvSqrt hl (Cfull u.1 w.1)) yuw).sub (hsKJet2Eval lam betaNat xyuw) := by
      rw [← hinv_cfz_eq]
      ext
      · exact hsKEval_sub hl hs2 hinv_full_is.1 hinv_cfz_is.1 hyuw
      · exact hsKEval_sub hl hs2 hinv_full_is.2.1 hinv_cfz_is.2.1 hyuw
      · exact hsKEval_sub hl hs2 hinv_full_is.2.2 hinv_cfz_is.2.2 hyuw
    have hbeta_ev : (hsKJet2Eval lam betaNat xyuw).add (hsKJet2Eval lam (betaErr u.1 w.1) yuw) =
        ((Jet2.invSqrt ⟨symC sd u w ξ ξ, 2 * symC sd u w ξ v, symC sd u w v v⟩).ofReal) := by
      rw [hbe_ev]
      have hcancel : ∀ x y : Jet2 ℂ, x.add (y.sub x) = y := fun x y => by ext <;> simp [Jet2.add, Jet2.sub]
      rw [hcancel, hsKJet2Eval_invSqrt hl hs hcd.1 (hcd.2.2.2.2.2.1.trans (by norm_num)) hyuw hCfull_real, hC_j]
      have hre_of : ∀ z : Jet2 ℝ, z.ofReal.re = z := fun z => by ext <;> simp [Jet2.ofReal, Jet2.re, Jet2.map]
      rw [hre_of]
    -- Exact `HasJet2At` of `t ↦ symC sd u w (ξ + t • v) (ξ + t • v)`, `symBeta`, and `symAlpha`!
    have hC_jet : HasJet2At (fun t : ℝ => symC sd u w (ξ + t • v) (ξ + t • v))
        ⟨symC sd u w ξ ξ, 2 * symC sd u w ξ v, symC sd u w v v⟩ := by
      have hpoly : (fun t : ℝ => symC sd u w (ξ + t • v) (ξ + t • v)) =
          fun t => symC sd u w ξ ξ + (2 * symC sd u w ξ v) * t + symC sd u w v v * (t * t) := funext fun t => by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          symC_symm sd u w v ξ]; ring
      rw [hpoly]
      have hlin := HasJet2At.linear (symC sd u w ξ ξ) (2 * symC sd u w ξ v)
      have ht := HasJet2At.linear (0 : ℝ) (1 : ℝ)
      have hquad := (HasJet2At.const (symC sd u w v v)).mul (ht.mul ht)
      have hj_eq : (Jet2.linear (symC sd u w ξ ξ) (2 * symC sd u w ξ v)).add
          ((Jet2.const (symC sd u w v v)).mul ((Jet2.linear (0 : ℝ) 1).mul (Jet2.linear (0 : ℝ) 1))) =
          ⟨symC sd u w ξ ξ, 2 * symC sd u w ξ v, symC sd u w v v⟩ := by
        ext <;> simp [Jet2.add, Jet2.mul, Jet2.linear, Jet2.const]
      rw [← hj_eq]
      refine (hlin.add hquad).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      dsimp only; simp only [smul_eq_mul]; ring
    have hbeta_jet : HasJet2At (fun t : ℝ => symBeta sd (ξ + t • v) u w)
        ((hsKJet2Eval lam betaNat xyuw).add (hsKJet2Eval lam (betaErr u.1 w.1) yuw)) := by
      rw [hbeta_ev]
      have hinv := (hC_jet.invSqrt (hpos_all u w)).ofReal
      refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [symBeta, hmask, ↓reduceIte, symInvSqrt]
    -- Now compute `hsKJet2Eval` of `alphaNat + alphaErr'` and match `symAlpha`!
    have h1A_ev : hsKJet2Eval lam oneSubAn xyuw = (Jet2.const (1 : ℂ)).sub (hsKJet2Eval lam An xyuw) := by
      ext
      · change hsKEval lam (fun n => hsKConst (k := 4) (1 : ℂ) n - An.c0 n) xyuw = 1 - hsKEval lam An.c0 xyuw
        rw [hsKEval_sub hl hs2 (hsK_const s 4 1).1 hAn_is.1 hxyuw, hsKEval_const]
      · change hsKEval lam (fun n => hsKConst (k := 4) (0 : ℂ) n - An.c1 n) xyuw = 0 - hsKEval lam An.c1 xyuw
        rw [hsKEval_sub hl hs2 (hsK_const s 4 0).1 hAn_is.2.1 hxyuw, hsKEval_const]
      · change hsKEval lam (fun n => hsKConst (k := 4) (0 : ℂ) n - An.c2 n) xyuw = 0 - hsKEval lam An.c2 xyuw
        rw [hsKEval_sub hl hs2 (hsK_const s 4 0).1 hAn_is.2.2 hxyuw, hsKEval_const]
    have h1Af_is := (hsKJet2_sub s (hsKJet2_const s 2 ⟨1, 0, 0⟩).1 hAf_is).1
    have h1Af_ev : hsKJet2Eval lam ((hsKJet2Const (k := 2) ⟨1, 0, 0⟩).sub (Afull u.1 w.1)) yuw =
        (Jet2.const (1 : ℂ)).sub (hsKJet2Eval lam (Afull u.1 w.1) yuw) := by
      ext
      · change hsKEval lam (fun n => hsKConst (k := 2) (1 : ℂ) n - (Afull u.1 w.1).c0 n) yuw = 1 - hsKEval lam (Afull u.1 w.1).c0 yuw
        rw [hsKEval_sub hl hs2 (hsK_const s 2 1).1 hAf_is.1 hyuw, hsKEval_const]
      · change hsKEval lam (fun n => hsKConst (k := 2) (0 : ℂ) n - (Afull u.1 w.1).c1 n) yuw = 0 - hsKEval lam (Afull u.1 w.1).c1 yuw
        rw [hsKEval_sub hl hs2 (hsK_const s 2 0).1 hAf_is.2.1 hyuw, hsKEval_const]
      · change hsKEval lam (fun n => hsKConst (k := 2) (0 : ℂ) n - (Afull u.1 w.1).c2 n) yuw = 0 - hsKEval lam (Afull u.1 w.1).c2 yuw
        rw [hsKEval_sub hl hs2 (hsK_const s 2 0).1 hAf_is.2.2 hyuw, hsKEval_const]
    have hAf_ev_split : hsKJet2Eval lam (Afull u.1 w.1) yuw =
        (hsKJet2Eval lam An xyuw).add (hsKJet2Eval lam (Ae u.1 w.1) yuw) := by
      have hfz : hsKJet2Eval lam (hsKJet2Freeze (k := 2) lam An xuw) yuw = hsKJet2Eval lam An xyuw := by
        rw [hsKJet2Eval_freeze (k := 2) hl hs2 hAn_is hxuw hyuw, happ]
      rw [← hfz]
      ext
      · exact hsKEval_add hl hs2 hAn_fz.1.1 (hAe_is u.1 w.1).1 hyuw
      · exact hsKEval_add hl hs2 hAn_fz.1.2.1 (hAe_is u.1 w.1).2.1 hyuw
      · exact hsKEval_add hl hs2 hAn_fz.1.2.2 (hAe_is u.1 w.1).2.2 hyuw
    have hbe_is : IsHsKJet2 s (betaErr u.1 w.1) := (hsKJet2_sub s hinv_full_is hinv_cfz_is).1
    have hbn_fz := hsKJet2_freeze_bound (k := 2) hl hs2 hbn.1 hxuw
    have halpha_ev : (hsKJet2Eval lam alphaNat xyuw).add (hsKJet2Eval lam (alphaErr' u.1 w.1) yuw) =
        ((hsKJet2Eval lam betaNat xyuw).add (hsKJet2Eval lam (betaErr u.1 w.1) yuw)).mul
          ((Jet2.const (1 : ℂ)).sub (hsKJet2Eval lam (Afull u.1 w.1) yuw)) := by
      have h1 : hsKJet2Eval lam alphaNat xyuw = (hsKJet2Eval lam betaNat xyuw).mul (hsKJet2Eval lam oneSubAn xyuw) :=
        hsKJet2Eval_mul hl hs hbn.1 h1A.1 hxyuw
      have hm1 := hsKJet2_mul hl hs hbe_is h1Af_is
      have hm2 := hsKJet2_mul hl hs hbn_fz.1 (hAe_is u.1 w.1)
      have h2 : hsKJet2Eval lam (alphaErr' u.1 w.1) yuw =
          ((hsKJet2Eval lam (betaErr u.1 w.1) yuw).mul (hsKJet2Eval lam ((hsKJet2Const (k := 2) ⟨1, 0, 0⟩).sub (Afull u.1 w.1)) yuw)).sub
            ((hsKJet2Eval lam (hsKJet2Freeze (k := 2) lam betaNat xuw) yuw).mul (hsKJet2Eval lam (Ae u.1 w.1) yuw)) := by
        rw [← hsKJet2Eval_mul hl hs hbe_is h1Af_is hyuw, ← hsKJet2Eval_mul hl hs hbn_fz.1 (hAe_is u.1 w.1) hyuw]
        ext
        · exact hsKEval_sub hl hs2 hm1.1.1 hm2.1.1 hyuw
        · exact hsKEval_sub hl hs2 hm1.1.2.1 hm2.1.2.1 hyuw
        · exact hsKEval_sub hl hs2 hm1.1.2.2 hm2.1.2.2 hyuw
      have h3 : hsKJet2Eval lam (hsKJet2Freeze (k := 2) lam betaNat xuw) yuw = hsKJet2Eval lam betaNat xyuw := by
        rw [hsKJet2Eval_freeze (k := 2) hl hs2 hbn.1 hxuw hyuw, happ]
      rw [h1, h2, h3, h1A_ev, h1Af_ev, hAf_ev_split]
      ext <;> simp [Jet2.add, Jet2.sub, Jet2.mul, Jet2.const] <;> ring
    have h1subA_jet : HasJet2At (fun t : ℝ => (1 : ℂ) - flatA hl (s := s) (h := h) hJ p m u w (ξ + t • v))
        ((Jet2.const (1 : ℂ)).sub (hsKJet2Eval lam (Afull u.1 w.1) yuw)) := by
      have hlin : HasJet2At (fun t : ℝ => flatA hl (s := s) (h := h) hJ p m u w (ξ + t • v))
          ⟨flatA hl (s := s) (h := h) hJ p m u w ξ, flatA hl (s := s) (h := h) hJ p m u w v, 0⟩ := by
        have hfl := HasJet2At.linear (flatA hl (s := s) (h := h) hJ p m u w ξ) (flatA hl (s := s) (h := h) hJ p m u w v)
        refine hfl.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp [map_add, map_smul, Complex.real_smul]
      rw [hA_j]
      exact (HasJet2At.const (1 : ℂ)).sub hlin
    have halpha_jet : HasJet2At (fun t : ℝ => symAlpha sd (ξ + t • v) u w)
        ((hsKJet2Eval lam alphaNat xyuw).add (hsKJet2Eval lam (alphaErr' u.1 w.1) yuw)) := by
      rw [halpha_ev]
      refine (hbeta_jet.mul h1subA_jet).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [symAlpha, symBeta, hmask, ↓reduceIte]; rfl
    exact ⟨halpha_jet, hbeta_jet⟩




/-! #### Part 4D: Generic `K`-Block `HsKJet2` Contraction on `DistinctCorners` and Diagonal Mask Removal -/

/-- Equivalence `Fin ((K - 4) + 4) ≃ Fin K` placing four pairwise distinct indices `(c₀, c₁, c₂, c₃)`
in the final four slots `K - 4, K - 4 + 1, K - 4 + 2, K - 4 + 3`. -/
def fourPinEquiv {K : ℕ} (c₀ c₁ c₂ c₃ : Fin K)
    (hdist : c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) :
    Fin ((K - 4) + 4) ≃ Fin K := by
  have hK4 : 4 ≤ K := by
    have hcard : ({c₀, c₁, c₂, c₃} : Finset (Fin K)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hdist.2.2.2.2.2]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({c₀, c₁, c₂, c₃} : Finset (Fin K))
    rw [hcard, Fintype.card_fin] at hle; exact hle
  let S : Finset (Fin K) := (((Finset.univ.erase c₀).erase c₁).erase c₂).erase c₃
  have hScard : S.card = K - 4 := by
    have hc1 : c₁ ∈ (Finset.univ : Finset (Fin K)).erase c₀ :=
      Finset.mem_erase.mpr ⟨hdist.1.symm, Finset.mem_univ _⟩
    have hc2 : c₂ ∈ ((Finset.univ : Finset (Fin K)).erase c₀).erase c₁ :=
      Finset.mem_erase.mpr ⟨hdist.2.2.2.1.symm, Finset.mem_erase.mpr ⟨hdist.2.1.symm, Finset.mem_univ _⟩⟩
    have hc3 : c₃ ∈ (((Finset.univ : Finset (Fin K)).erase c₀).erase c₁).erase c₂ :=
      Finset.mem_erase.mpr ⟨hdist.2.2.2.2.2.symm, Finset.mem_erase.mpr ⟨hdist.2.2.2.2.1.symm,
        Finset.mem_erase.mpr ⟨hdist.2.2.1.symm, Finset.mem_univ _⟩⟩⟩
    rw [Finset.card_erase_of_mem hc3, Finset.card_erase_of_mem hc2,
      Finset.card_erase_of_mem hc1, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_univ, Fintype.card_fin]; omega
  let eS : Fin (K - 4) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let toF : Fin ((K - 4) + 4) → Fin K := fun i =>
    if hlt : i.val < K - 4 then (eS ⟨i.val, hlt⟩).val
    else if i.val = K - 4 then c₀
    else if i.val = K - 4 + 1 then c₁
    else if i.val = K - 4 + 2 then c₂
    else c₃
  have hmem_ne : ∀ q : Fin (K - 4), (eS q).val ≠ c₀ ∧ (eS q).val ≠ c₁ ∧ (eS q).val ≠ c₂ ∧ (eS q).val ≠ c₃ := fun q => by
    have hm := (eS q).2
    have h3 := Finset.mem_erase.mp hm
    have h2 := Finset.mem_erase.mp h3.2
    have h1 := Finset.mem_erase.mp h2.2
    have h0 := Finset.mem_erase.mp h1.2
    exact ⟨h0.1, h1.1, h2.1, h3.1⟩
  have hinj : Function.Injective toF := fun a b hab => by
    dsimp only [toF] at hab
    by_cases ha : a.val < K - 4 <;> by_cases hb : b.val < K - 4
    · rw [dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (eS.injective (Subtype.ext hab)))
    · rw [dif_pos ha, dif_neg hb] at hab
      have hne := hmem_ne ⟨a.val, ha⟩
      split_ifs at hab <;> [exact (hne.1 hab).elim; exact (hne.2.1 hab).elim; exact (hne.2.2.1 hab).elim; exact (hne.2.2.2 hab).elim]
    · rw [dif_neg ha, dif_pos hb] at hab
      have hne := hmem_ne ⟨b.val, hb⟩
      split_ifs at hab <;> [exact (hne.1 hab.symm).elim; exact (hne.2.1 hab.symm).elim; exact (hne.2.2.1 hab.symm).elim; exact (hne.2.2.2 hab.symm).elim]
    · rw [dif_neg ha, dif_neg hb] at hab
      have ha_lt := a.isLt; have hb_lt := b.isLt
      split_ifs at hab <;>
        first
        | exact Fin.ext (by omega)
        | exact (hdist.1 hab).elim | exact (hdist.1 hab.symm).elim
        | exact (hdist.2.1 hab).elim | exact (hdist.2.1 hab.symm).elim
        | exact (hdist.2.2.1 hab).elim | exact (hdist.2.2.1 hab.symm).elim
        | exact (hdist.2.2.2.1 hab).elim | exact (hdist.2.2.2.1 hab.symm).elim
        | exact (hdist.2.2.2.2.1 hab).elim | exact (hdist.2.2.2.2.1 hab.symm).elim
        | exact (hdist.2.2.2.2.2 hab).elim | exact (hdist.2.2.2.2.2 hab.symm).elim
  exact Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, by simp; omega⟩)

theorem fourPinEquiv_c0 {K : ℕ} (c₀ c₁ c₂ c₃ : Fin K)
    (hdist : c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) :
    fourPinEquiv c₀ c₁ c₂ c₃ hdist ⟨K - 4, by omega⟩ = c₀ := by
  unfold fourPinEquiv; simp

theorem fourPinEquiv_c1 {K : ℕ} (c₀ c₁ c₂ c₃ : Fin K)
    (hdist : c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) :
    fourPinEquiv c₀ c₁ c₂ c₃ hdist ⟨K - 4 + 1, by omega⟩ = c₁ := by
  unfold fourPinEquiv; simp

theorem fourPinEquiv_c2 {K : ℕ} (c₀ c₁ c₂ c₃ : Fin K)
    (hdist : c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) :
    fourPinEquiv c₀ c₁ c₂ c₃ hdist ⟨K - 4 + 2, by omega⟩ = c₂ := by
  unfold fourPinEquiv; simp

theorem fourPinEquiv_c3 {K : ℕ} (c₀ c₁ c₂ c₃ : Fin K)
    (hdist : c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) :
    fourPinEquiv c₀ c₁ c₂ c₃ hdist ⟨K - 4 + 3, by omega⟩ = c₃ := by
  unfold fourPinEquiv; simp

private theorem hsKEval_fin0 (lam : ℝ) (F : (Fin 0 → ℕ) → ℂ) :
    hsKEval lam F Fin.elim0 = F Fin.elim0 := by
  unfold hsKEval
  rw [tsum_eq_single Fin.elim0 (fun n hn => (hn (Subsingleton.elim n Fin.elim0)).elim)]
  simp

private theorem hsK_sliceAt_isHsK {s k : ℕ} {F : (Fin (k + 1) → ℕ) → ℂ} (hF : IsHsK s F) (m : ℕ) :
    IsHsK s (fun n : Fin k → ℕ => F (Fin.cons m n)) := by
  have hinj : Function.Injective (fun n : Fin k → ℕ => (Fin.cons m n : Fin (k + 1) → ℕ)) := fun a b hab => by
    funext j; simpa using congrFun hab j.succ
  have hw0 : 0 < ((m : ℝ) + 1) ^ (2 * s) := by positivity
  exact ((hF.comp_injective hinj).mul_left (((m : ℝ) + 1) ^ (2 * s))⁻¹).congr fun n => by
    dsimp only [Function.comp_def]; unfold hsKWeight; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw0.ne', one_mul]

/-- **Generic 4-Corner Native Contraction (`opN 0` on `r` internal blocks + 4× `opN h` on 4 corners):**
maps `HsK s (2 * r + 8)` to `HsK s 4` with norm `≤ B_N^4 * B_N0^r * hsKNorm s F` and exact
coordinate evaluation at every `idx : HeadIdx4 h`! -/
theorem fourCornerN_contract_bound {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hs : 3 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} {B_N0 B_N : ℝ} (hBN0 : 0 ≤ B_N0) (hBN : 0 ≤ B_N)
    (hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
      hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G)
    (hopN : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b h G) ∧
      hs1Norm s (opN hl hJ₀ hJ τ b h G) ≤ B_N * hs2Norm s G)
    (r : ℕ) {F : (Fin (2 * r + 8) → ℕ) → ℂ} (hF : IsHsK s F) :
    ∃ H4 : (Fin 4 → ℕ) → ℂ,
      IsHsK s H4 ∧ hsKNorm s H4 ≤ B_N ^ 4 * B_N0 ^ r * hsKNorm s F ∧
      ∀ idx : HeadIdx4 h,
        H4 idx.val =
          ∑ us : Fin (r + 4) → Fin J₀ × Fin J,
            (∏ q : Fin (r + 4), ((wtPM_pos hl hJ₀ hJ τ b (us q) : ℝ) : ℂ)) *
            ((orthoQHermite lam (idx.val 0) (newCellRep hl hJ (us ⟨r, by omega⟩).2) : ℝ) : ℂ) *
            ((orthoQHermite lam (idx.val 1) (newCellRep hl hJ (us ⟨r + 1, by omega⟩).2) : ℝ) : ℂ) *
            ((orthoQHermite lam (idx.val 2) (newCellRep hl hJ (us ⟨r + 2, by omega⟩).2) : ℝ) : ℂ) *
            ((orthoQHermite lam (idx.val 3) (newCellRep hl hJ (us ⟨r + 3, by omega⟩).2) : ℝ) : ℂ) *
            hsKEval lam F (fun j : Fin (2 * r + 8) =>
              if j.val % 2 = 0 then coarseCentroid hl hJ₀ (us ⟨j.val / 2, by omega⟩).1
              else newCellRep hl hJ (us ⟨j.val / 2, by omega⟩).2) := by
  let F8 : (Fin 8 → ℕ) → ℂ := iterContractOpN0 hl hJ₀ hJ τ b r F
  have hF8 := iterContractOpN0_bound hl hs hJ₀ hJ hBN0 hopN0 r 8 hF
  -- Step 1: contract `(x0, y0)` → mode `m0` at slot `0`, leaving `(m0, x1, y1, x2, y2, x3, y3)` (`Fin 7`):
  let G7 : (Fin 7 → ℕ) → ℂ := liftOp2 (opN hl hJ₀ hJ τ b h) F8
  have hG7 := liftOp2_hsK_bound (opN hl hJ₀ hJ τ b h) hBN hopN hF8.1
  -- Step 2: move `m0` to the back `(x1, y1, x2, y2, x3, y3, m0)`, contract `(x1, y1)` → `(m1, x2, y2, x3, y3, m0)` (`Fin 6`):
  let p7 : Fin 7 ≃ Fin 7 :=
    { toFun := fun i => ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
      invFun := fun i => ⟨(i.val + 6) % 7, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega) }
  let G7r := hsKReindex p7 G7
  have hG7r := hsK_reindex s p7 hG7.1
  let G6 : (Fin 6 → ℕ) → ℂ := liftOp2 (opN hl hJ₀ hJ τ b h) G7r
  have hG6 := liftOp2_hsK_bound (opN hl hJ₀ hJ τ b h) hBN hopN hG7r.1
  -- Step 3: move `m1` to the back `(x2, y2, x3, y3, m0, m1)`, contract `(x2, y2)` → `(m2, x3, y3, m0, m1)` (`Fin 5`):
  let p6 : Fin 6 ≃ Fin 6 :=
    { toFun := fun i => ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩
      invFun := fun i => ⟨(i.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega) }
  let G6r := hsKReindex p6 G6
  have hG6r := hsK_reindex s p6 hG6.1
  let G5 : (Fin 5 → ℕ) → ℂ := liftOp2 (opN hl hJ₀ hJ τ b h) G6r
  have hG5 := liftOp2_hsK_bound (opN hl hJ₀ hJ τ b h) hBN hopN hG6r.1
  -- Step 4: move `m2` to the back `(x3, y3, m0, m1, m2)`, contract `(x3, y3)` → `(m3, m0, m1, m2)` (`Fin 4`):
  let p5 : Fin 5 ≃ Fin 5 :=
    { toFun := fun i => ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      invFun := fun i => ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega) }
  let G5r := hsKReindex p5 G5
  have hG5r := hsK_reindex s p5 hG5.1
  let G4 : (Fin 4 → ℕ) → ℂ := liftOp2 (opN hl hJ₀ hJ τ b h) G5r
  have hG4 := liftOp2_hsK_bound (opN hl hJ₀ hJ τ b h) hBN hopN hG5r.1
  -- Step 5: move `m3` to the back `(m0, m1, m2, m3)`:
  let p4 : Fin 4 ≃ Fin 4 :=
    { toFun := fun i => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      invFun := fun i => ⟨(i.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega) }
  let H4 := hsKReindex p4 G4
  have hH4 := hsK_reindex s p4 hG4.1
  refine ⟨H4, hH4.1, ?_, fun idx => ?_⟩
  · calc hsKNorm s H4 = hsKNorm s G4 := hH4.2
      _ ≤ B_N * hsKNorm s G5r := hG4.2
      _ = B_N * hsKNorm s G5 := by rw [hG5r.2]
      _ ≤ B_N * (B_N * hsKNorm s G6r) := mul_le_mul_of_nonneg_left hG5.2 hBN
      _ = B_N * (B_N * hsKNorm s G6) := by rw [hG6r.2]
      _ ≤ B_N * (B_N * (B_N * hsKNorm s G7r)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG6.2 hBN) hBN
      _ = B_N * (B_N * (B_N * hsKNorm s G7)) := by rw [hG7r.2]
      _ ≤ B_N * (B_N * (B_N * (B_N * hsKNorm s F8))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG7.2 hBN) hBN) hBN
      _ ≤ B_N * (B_N * (B_N * (B_N * (B_N0 ^ r * hsKNorm s F)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF8.2.1 hBN) hBN) hBN) hBN
      _ = B_N ^ 4 * B_N0 ^ r * hsKNorm s F := by ring
  · -- Evaluate `H4 idx.val` by peeling `m3, m2, m1, m0` sequentially using `liftOp2_opN_eval_coord`!
    let m0 := idx.val 0; let m1 := idx.val 1; let m2 := idx.val 2; let m3 := idx.val 3
    have hsum_idx : idx.val 0 + idx.val 1 + idx.val 2 + idx.val 3 ≤ h := mem_headIdx4Finset_iff.mp idx.2
    have hm0 : m0 ≤ h := by dsimp only [m0]; omega
    have hm1 : m1 ≤ h := by dsimp only [m1]; omega
    have hm2 : m2 ≤ h := by dsimp only [m2]; omega
    have hm3 : m3 ≤ h := by dsimp only [m3]; omega
    -- Slice `G7` at `m0` → `S6 : (Fin 6 → ℕ) → ℂ`:
    let S6 : (Fin 6 → ℕ) → ℂ := fun n => G7 (Fin.cons m0 n)
    have hS6_is : IsHsK s S6 := hsK_sliceAt_isHsK hG7.1 m0
    have hS6_ev : ∀ zs : Fin 6 → ℝ, (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam S6 zs = ∑ u0 : Fin J₀ × Fin J, ((wtPM_pos hl hJ₀ hJ τ b u0 : ℝ) : ℂ) *
          ((orthoQHermite lam m0 (newCellRep hl hJ u0.2) : ℝ) : ℂ) *
          hsKEval lam F8 (Fin.cons (coarseCentroid hl hJ₀ u0.1) (Fin.cons (newCellRep hl hJ u0.2) zs)) := fun zs hzs => by
      rw [liftOp2_opN_eval_coord hl (by omega) hJ₀ hJ τ b hF8.1 hm0 hzs, Fintype.sum_prod_type]
    -- Slice `G6` at `(m1, m0)` = `fun n => liftOp2 opN S6 (Fin.cons m1 n)`!
    let S4 : (Fin 4 → ℕ) → ℂ := fun n => liftOp2 (opN hl hJ₀ hJ τ b h) S6 (Fin.cons m1 n)
    have hS4_is : IsHsK s S4 := hsK_sliceAt_isHsK (liftOp2_hsK_bound (opN hl hJ₀ hJ τ b h) hBN hopN hS6_is).1 m1
    have hS4_eq : ∀ n : Fin 4 → ℕ, G6 (Fin.cons m1 (Fin.snoc (α := fun _ => ℕ) n m0)) = S4 n := fun n => by
      unfold G6 S4 liftOp2; congr 1; funext p q
      unfold G7r hsKReindex S6; congr 1; funext j; fin_cases j <;> rfl
    have hS4_ev : ∀ zs : Fin 4 → ℝ, (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam S4 zs = ∑ u1 : Fin J₀ × Fin J, ((wtPM_pos hl hJ₀ hJ τ b u1 : ℝ) : ℂ) *
          ((orthoQHermite lam m1 (newCellRep hl hJ u1.2) : ℝ) : ℂ) *
          hsKEval lam S6 (Fin.cons (coarseCentroid hl hJ₀ u1.1) (Fin.cons (newCellRep hl hJ u1.2) zs)) := fun zs hzs => by
      rw [liftOp2_opN_eval_coord hl (by omega) hJ₀ hJ τ b hS6_is hm1 hzs, Fintype.sum_prod_type]
    -- Slice `G5` at `(m2, m0, m1)` = `fun n => liftOp2 opN S4 (Fin.cons m2 n)`!
    let S2 : (Fin 2 → ℕ) → ℂ := fun n => liftOp2 (opN hl hJ₀ hJ τ b h) S4 (Fin.cons m2 n)
    have hS2_is : IsHsK s S2 := hsK_sliceAt_isHsK (liftOp2_hsK_bound (opN hl hJ₀ hJ τ b h) hBN hopN hS4_is).1 m2
    have hS2_eq : ∀ n : Fin 2 → ℕ, G5 (Fin.cons m2 (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) n m0) m1)) = S2 n := fun n => by
      unfold G5 S2 liftOp2; congr 1; funext p q
      unfold G6r hsKReindex
      simp only [Fin.cons_succ]
      have harg : (Fin.cons (α := fun _ => ℕ) p (Fin.cons (α := fun _ => ℕ) q (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) n m0) m1))) ∘ p6.symm =
          Fin.cons (α := fun _ => ℕ) m1 (Fin.snoc (α := fun _ => ℕ) (Fin.cons (α := fun _ => ℕ) p (Fin.cons (α := fun _ => ℕ) q n) : Fin 4 → ℕ) m0) := by
        funext j; fin_cases j <;> rfl
      rw [harg, hS4_eq]
    have hS2_ev : ∀ zs : Fin 2 → ℝ, (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam S2 zs = ∑ u2 : Fin J₀ × Fin J, ((wtPM_pos hl hJ₀ hJ τ b u2 : ℝ) : ℂ) *
          ((orthoQHermite lam m2 (newCellRep hl hJ u2.2) : ℝ) : ℂ) *
          hsKEval lam S4 (Fin.cons (coarseCentroid hl hJ₀ u2.1) (Fin.cons (newCellRep hl hJ u2.2) zs)) := fun zs hzs => by
      rw [liftOp2_opN_eval_coord hl (by omega) hJ₀ hJ τ b hS4_is hm2 hzs, Fintype.sum_prod_type]
    -- Slice `H4 idx.val` = `liftOp2 opN S2 (Fin.cons m3 Fin.elim0)`:
    have hH4_eq : H4 idx.val = liftOp2 (opN hl hJ₀ hJ τ b h) S2 (Fin.cons m3 Fin.elim0) := by
      unfold H4 hsKReindex G4 liftOp2
      dsimp only [Function.comp_apply]
      have h0 : idx.val (p4.symm 0) = m3 := rfl
      rw [h0]; congr 1; funext p q
      unfold G5r hsKReindex
      have harg : (Fin.cons (α := fun _ => ℕ) p (Fin.cons (α := fun _ => ℕ) q fun i : Fin 3 => idx.val (p4.symm i.succ))) ∘ p5.symm =
          Fin.cons (α := fun _ => ℕ) m2 (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) ![p, q] m0) m1) := by
        funext ⟨j, hj⟩
        match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [p4, p5, m0, m1, m2, Fin.cons]; rfl
      rw [harg, hS2_eq]
      exact congrArg S2 (funext fun i => by fin_cases i <;> rfl)
    rw [hH4_eq, ← hsKEval_fin0 lam (fun n : Fin 0 → ℕ => liftOp2 (opN hl hJ₀ hJ τ b h) S2 (Fin.cons m3 n)),
      liftOp2_opN_eval_coord hl (by omega) hJ₀ hJ τ b hS2_is hm3 (fun j => j.elim0),
      ← Fintype.sum_prod_type (f := fun u3 : Fin J₀ × Fin J =>
        ((wtPM_pos hl hJ₀ hJ τ b u3 : ℝ) : ℂ) *
        ((orthoQHermite lam m3 (newCellRep hl hJ u3.2) : ℝ) : ℂ) *
        hsKEval lam S2 (Fin.cons (coarseCentroid hl hJ₀ u3.1) (Fin.cons (newCellRep hl hJ u3.2) Fin.elim0)))]
    -- Expand `hS2_ev`, `hS4_ev`, `hS6_ev`, and `hF8.2.2`:
    have hexp : (∑ u3 : Fin J₀ × Fin J, ((wtPM_pos hl hJ₀ hJ τ b u3 : ℝ) : ℂ) *
          ((orthoQHermite lam m3 (newCellRep hl hJ u3.2) : ℝ) : ℂ) *
          hsKEval lam S2 (Fin.cons (coarseCentroid hl hJ₀ u3.1) (Fin.cons (newCellRep hl hJ u3.2) Fin.elim0))) =
        ∑ u3 : Fin J₀ × Fin J, ∑ u2 : Fin J₀ × Fin J, ∑ u1 : Fin J₀ × Fin J, ∑ u0 : Fin J₀ × Fin J,
          ∑ ui : Fin r → Fin J₀ × Fin J,
            (((wtPM_pos hl hJ₀ hJ τ b u0 : ℝ) : ℂ) * ((wtPM_pos hl hJ₀ hJ τ b u1 : ℝ) : ℂ) *
             ((wtPM_pos hl hJ₀ hJ τ b u2 : ℝ) : ℂ) * ((wtPM_pos hl hJ₀ hJ τ b u3 : ℝ) : ℂ) *
             ∏ q : Fin r, ((wtPM_pos hl hJ₀ hJ τ b (ui q) : ℝ) : ℂ)) *
            ((orthoQHermite lam m0 (newCellRep hl hJ u0.2) : ℝ) : ℂ) *
            ((orthoQHermite lam m1 (newCellRep hl hJ u1.2) : ℝ) : ℂ) *
            ((orthoQHermite lam m2 (newCellRep hl hJ u2.2) : ℝ) : ℂ) *
            ((orthoQHermite lam m3 (newCellRep hl hJ u3.2) : ℝ) : ℂ) *
            hsKEval lam F (fun j : Fin (2 * r + 8) =>
              if hlt : j.val < 2 * r then
                if j.val % 2 = 0 then coarseCentroid hl hJ₀ (ui ⟨j.val / 2, by omega⟩).1
                else newCellRep hl hJ (ui ⟨j.val / 2, by omega⟩).2
              else
                (![coarseCentroid hl hJ₀ u0.1, newCellRep hl hJ u0.2,
                   coarseCentroid hl hJ₀ u1.1, newCellRep hl hJ u1.2,
                   coarseCentroid hl hJ₀ u2.1, newCellRep hl hJ u2.2,
                   coarseCentroid hl hJ₀ u3.1, newCellRep hl hJ u3.2] : Fin 8 → ℝ) ⟨j.val - 2 * r, by omega⟩) := by
      refine Finset.sum_congr rfl fun u3 _ => ?_
      have hz2 : ∀ j : Fin 2, Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u3.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u3.2) (Fin.elim0 : Fin 0 → ℝ)) j ∈
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
        fin_cases j; exact coarseCentroid_mem hl hJ₀ _; exact newCellRep_mem hl hJ _
      rw [hS2_ev _ hz2, Finset.mul_sum]; refine Finset.sum_congr rfl fun u2 _ => ?_
      have hz4 : ∀ j : Fin 4, Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u2.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u2.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u3.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u3.2) (Fin.elim0 : Fin 0 → ℝ)))) j ∈
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
        fin_cases j <;> first | exact coarseCentroid_mem hl hJ₀ _ | exact newCellRep_mem hl hJ _
      rw [hS4_ev _ hz4, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u1 _ => ?_
      have hz6 : ∀ j : Fin 6, Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u1.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u1.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u2.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u2.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u3.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u3.2) (Fin.elim0 : Fin 0 → ℝ)))))) j ∈
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
        fin_cases j <;> first | exact coarseCentroid_mem hl hJ₀ _ | exact newCellRep_mem hl hJ _
      rw [hS6_ev _ hz6, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u0 _ => ?_
      have hz8 : ∀ j : Fin 8, Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u0.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u0.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u1.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u1.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u2.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u2.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u3.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u3.2) (Fin.elim0 : Fin 0 → ℝ)))))))) j ∈
          Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun j => by
        fin_cases j <;> first | exact coarseCentroid_mem hl hJ₀ _ | exact newCellRep_mem hl hJ _
      have heq8 : Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u0.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u0.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u1.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u1.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u2.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u2.2)
          (Fin.cons (α := fun _ => ℝ) (coarseCentroid hl hJ₀ u3.1) (Fin.cons (α := fun _ => ℝ) (newCellRep hl hJ u3.2) (Fin.elim0 : Fin 0 → ℝ)))))))) =
          ![coarseCentroid hl hJ₀ u0.1, newCellRep hl hJ u0.2, coarseCentroid hl hJ₀ u1.1, newCellRep hl hJ u1.2,
            coarseCentroid hl hJ₀ u2.1, newCellRep hl hJ u2.2, coarseCentroid hl hJ₀ u3.1, newCellRep hl hJ u3.2] := by
        funext j; fin_cases j <;> rfl
      rw [heq8] at hz8 ⊢
      rw [hF8.2.2 _ hz8, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ui _ => by ring
    rw [hexp]
    -- Reindex `(u3, u2, u1, u0, ui)` ↔ `us : Fin (r + 4) → Fin J₀ × Fin J`:
    let eU : ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ×
        (Fin r → Fin J₀ × Fin J)) ≃ (Fin (r + 4) → Fin J₀ × Fin J) :=
      { toFun := fun ⟨u3, u2, u1, u0, ui⟩ q =>
          if hlt : q.val < r then ui ⟨q.val, hlt⟩
          else if q.val = r then u0
          else if q.val = r + 1 then u1
          else if q.val = r + 2 then u2
          else u3
        invFun := fun us => ⟨us ⟨r + 3, by omega⟩, us ⟨r + 2, by omega⟩, us ⟨r + 1, by omega⟩,
          us ⟨r, by omega⟩, fun q => us ⟨q.val, by omega⟩⟩
        left_inv := fun ⟨u3, u2, u1, u0, ui⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun q => ?_)))) <;> simp
        right_inv := fun us => funext fun q => by
          dsimp only; split_ifs with h1 h2 h3 h4
          · rfl
          · exact congrArg us (Fin.ext h2.symm)
          · exact congrArg us (Fin.ext h3.symm)
          · exact congrArg us (Fin.ext h4.symm)
          · have := q.isLt; exact congrArg us (Fin.ext (by dsimp only; omega)) }
    rw [← eU.sum_comp]; symm
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u3 _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u2 _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u0 _ => ?_
    refine Finset.sum_congr rfl fun ui _ => ?_
    have hprod_eq : (∏ q : Fin (r + 4), ((wtPM_pos hl hJ₀ hJ τ b (eU (u3, u2, u1, u0, ui) q) : ℝ) : ℂ)) =
        ((wtPM_pos hl hJ₀ hJ τ b u0 : ℝ) : ℂ) * ((wtPM_pos hl hJ₀ hJ τ b u1 : ℝ) : ℂ) *
        ((wtPM_pos hl hJ₀ hJ τ b u2 : ℝ) : ℂ) * ((wtPM_pos hl hJ₀ hJ τ b u3 : ℝ) : ℂ) *
        ∏ q : Fin r, ((wtPM_pos hl hJ₀ hJ τ b (ui q) : ℝ) : ℂ) := by
      rw [Fin.prod_univ_add, Fin.prod_univ_four]
      have hl1 : (∏ i : Fin r, ((wtPM_pos hl hJ₀ hJ τ b (eU (u3, u2, u1, u0, ui) (Fin.castAdd 4 i)) : ℝ) : ℂ)) =
          ∏ q : Fin r, ((wtPM_pos hl hJ₀ hJ τ b (ui q) : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun i _ => by simp [eU]
      rw [hl1]; simp [eU]; ring
    have harg_eq : (fun j : Fin (2 * r + 8) =>
          if hlt : j.val < 2 * r then
            if j.val % 2 = 0 then coarseCentroid hl hJ₀ (ui ⟨j.val / 2, by omega⟩).1
            else newCellRep hl hJ (ui ⟨j.val / 2, by omega⟩).2
          else
            (![coarseCentroid hl hJ₀ u0.1, newCellRep hl hJ u0.2,
               coarseCentroid hl hJ₀ u1.1, newCellRep hl hJ u1.2,
               coarseCentroid hl hJ₀ u2.1, newCellRep hl hJ u2.2,
               coarseCentroid hl hJ₀ u3.1, newCellRep hl hJ u3.2] : Fin 8 → ℝ) ⟨j.val - 2 * r, by omega⟩) =
        (fun j : Fin (2 * r + 8) =>
          if j.val % 2 = 0 then coarseCentroid hl hJ₀ (eU (u3, u2, u1, u0, ui) ⟨j.val / 2, by omega⟩).1
          else newCellRep hl hJ (eU (u3, u2, u1, u0, ui) ⟨j.val / 2, by omega⟩).2) := by
      funext j; dsimp only [eU, Equiv.coe_fn_mk]
      by_cases hlt : j.val < 2 * r
      · rw [dif_pos hlt, dif_pos (by omega)]
      · rw [dif_neg hlt, dif_neg (by omega)]
        have hjlt := j.isLt
        have hcases : j.val = 2 * r ∨ j.val = 2 * r + 1 ∨ j.val = 2 * r + 2 ∨ j.val = 2 * r + 3 ∨
            j.val = 2 * r + 4 ∨ j.val = 2 * r + 5 ∨ j.val = 2 * r + 6 ∨ j.val = 2 * r + 7 := by omega
        rcases hcases with h | h | h | h | h | h | h | h <;>
          (simp only [h, show ∀ k, (2 * r + k) - 2 * r = k by intro; omega]; norm_num;
           try (rw [if_pos (by omega)]; rfl);
           try (rw [if_neg (by omega)]; rfl);
           try (split_ifs <;> first | rfl | omega))
    rw [hprod_eq, harg_eq]; simp [eU, m0, m1, m2, m3]

/-- **Generic 4-Corner Discrepancy Contraction (`opM 0` on `r` internal blocks + 4× `opM h` on 4 corners):**
for fixed `β : Fin (r + 4) → Fin J₀`, maps `HsK s (r + 4)` (in `y`-coords only) to `HsK s 4` with norm
`≤ B_M^4 * B_M0^r * hsKNorm s F` and exact evaluation at every `idx : HeadIdx4 h`! -/
theorem fourCornerM_contract_bound {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hs : 3 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} {B_M0 B_M : ℝ} (hBM0 : 0 ≤ B_M0) (hBM : 0 ≤ B_M)
    (hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
      hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f)
    (hopM : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b h α f) ∧
      hs1Norm s (opM hl hJ₀ hJ τ b h α f) ≤ B_M * hs1Norm s f)
    (r : ℕ) (β : Fin (r + 4) → Fin J₀) {F : (Fin (r + 4) → ℕ) → ℂ} (hF : IsHsK s F) :
    ∃ H4 : (Fin 4 → ℕ) → ℂ,
      IsHsK s H4 ∧ hsKNorm s H4 ≤ B_M ^ 4 * B_M0 ^ r * hsKNorm s F ∧
      ∀ idx : HeadIdx4 h,
        H4 idx.val =
          ∑ as : Fin (r + 4) → Fin J,
            (∏ q : Fin (r + 4), (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β q, as q) : ℝ) : ℂ)) *
            ((orthoQHermite lam (idx.val 0) (newCellRep hl hJ (as ⟨r, by omega⟩)) : ℝ) : ℂ) *
            ((orthoQHermite lam (idx.val 1) (newCellRep hl hJ (as ⟨r + 1, by omega⟩)) : ℝ) : ℂ) *
            ((orthoQHermite lam (idx.val 2) (newCellRep hl hJ (as ⟨r + 2, by omega⟩)) : ℝ) : ℂ) *
            ((orthoQHermite lam (idx.val 3) (newCellRep hl hJ (as ⟨r + 3, by omega⟩)) : ℝ) : ℂ) *
            hsKEval lam F (fun q : Fin (r + 4) => newCellRep hl hJ (as q)) := by
  let β_int : Fin r → Fin J₀ := fun q => β ⟨q.val, by omega⟩
  let β0 := β ⟨r, by omega⟩; let β1 := β ⟨r + 1, by omega⟩
  let β2 := β ⟨r + 2, by omega⟩; let β3 := β ⟨r + 3, by omega⟩
  let F4 : (Fin 4 → ℕ) → ℂ := iterContractOpM0 hl hJ₀ hJ τ b r β_int F
  have hF4 := iterContractOpM0_bound hl hs hJ₀ hJ hBM0 hopM0 r 4 β_int hF
  let p4 : Fin 4 ≃ Fin 4 :=
    { toFun := fun i => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      invFun := fun i => ⟨(i.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega)
      right_inv := fun i => Fin.ext (by have := i.isLt; dsimp only; omega) }
  let G1 := liftOp1 (opM hl hJ₀ hJ τ b h β0) F4
  have hG1 := liftOp1_hsK_bound (opM hl hJ₀ hJ τ b h β0) hBM (hopM β0) hF4.1
  let G1r := hsKReindex p4 G1; have hG1r := hsK_reindex s p4 hG1.1
  let G2 := liftOp1 (opM hl hJ₀ hJ τ b h β1) G1r
  have hG2 := liftOp1_hsK_bound (opM hl hJ₀ hJ τ b h β1) hBM (hopM β1) hG1r.1
  let G2r := hsKReindex p4 G2; have hG2r := hsK_reindex s p4 hG2.1
  let G3 := liftOp1 (opM hl hJ₀ hJ τ b h β2) G2r
  have hG3 := liftOp1_hsK_bound (opM hl hJ₀ hJ τ b h β2) hBM (hopM β2) hG2r.1
  let G3r := hsKReindex p4 G3; have hG3r := hsK_reindex s p4 hG3.1
  let G4 := liftOp1 (opM hl hJ₀ hJ τ b h β3) G3r
  have hG4 := liftOp1_hsK_bound (opM hl hJ₀ hJ τ b h β3) hBM (hopM β3) hG3r.1
  let H4 := hsKReindex p4 G4; have hH4 := hsK_reindex s p4 hG4.1
  refine ⟨H4, hH4.1, ?_, fun idx => ?_⟩
  · calc hsKNorm s H4 = hsKNorm s G4 := hH4.2
      _ ≤ B_M * hsKNorm s G3r := hG4.2
      _ = B_M * hsKNorm s G3 := by rw [hG3r.2]
      _ ≤ B_M * (B_M * hsKNorm s G2r) := mul_le_mul_of_nonneg_left hG3.2 hBM
      _ = B_M * (B_M * hsKNorm s G2) := by rw [hG2r.2]
      _ ≤ B_M * (B_M * (B_M * hsKNorm s G1r)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG2.2 hBM) hBM
      _ = B_M * (B_M * (B_M * hsKNorm s G1)) := by rw [hG1r.2]
      _ ≤ B_M * (B_M * (B_M * (B_M * hsKNorm s F4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG1.2 hBM) hBM) hBM
      _ ≤ B_M * (B_M * (B_M * (B_M * (B_M0 ^ r * hsKNorm s F)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF4.2.1 hBM) hBM) hBM) hBM
      _ = B_M ^ 4 * B_M0 ^ r * hsKNorm s F := by ring
  · let m0 := idx.val 0; let m1 := idx.val 1; let m2 := idx.val 2; let m3 := idx.val 3
    have hsum_idx : idx.val 0 + idx.val 1 + idx.val 2 + idx.val 3 ≤ h := mem_headIdx4Finset_iff.mp idx.2
    have hm0 : m0 ≤ h := by dsimp only [m0]; omega
    have hm1 : m1 ≤ h := by dsimp only [m1]; omega
    have hm2 : m2 ≤ h := by dsimp only [m2]; omega
    have hm3 : m3 ≤ h := by dsimp only [m3]; omega
    let S3 : (Fin 3 → ℕ) → ℂ := fun n => G1 (Fin.cons m0 n)
    have hS3_is : IsHsK s S3 := hsK_sliceAt_isHsK hG1.1 m0
    have hS3_ev : ∀ zs : Fin 3 → ℝ, (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam S3 zs = ∑ a0 : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β0, a0) : ℝ) : ℂ) *
          ((orthoQHermite lam m0 (newCellRep hl hJ a0) : ℝ) : ℂ) *
          hsKEval lam F4 (Fin.cons (newCellRep hl hJ a0) zs) := fun zs hzs =>
      liftOp1_opM_eval_coord hl (by omega) hJ₀ hJ τ b β0 hF4.1 hm0 hzs
    let S2 : (Fin 2 → ℕ) → ℂ := fun n => liftOp1 (opM hl hJ₀ hJ τ b h β1) S3 (Fin.cons m1 n)
    have hS2_is : IsHsK s S2 := hsK_sliceAt_isHsK (liftOp1_hsK_bound (opM hl hJ₀ hJ τ b h β1) hBM (hopM β1) hS3_is).1 m1
    have hS2_eq : ∀ n : Fin 2 → ℕ, G2 (Fin.cons m1 (Fin.snoc (α := fun _ => ℕ) n m0)) = S2 n := fun n => by
      unfold G2 S2 liftOp1; congr 1; funext p
      unfold G1r hsKReindex S3; congr 1; funext j; fin_cases j <;> rfl
    have hS2_ev : ∀ zs : Fin 2 → ℝ, (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam S2 zs = ∑ a1 : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β1, a1) : ℝ) : ℂ) *
          ((orthoQHermite lam m1 (newCellRep hl hJ a1) : ℝ) : ℂ) *
          hsKEval lam S3 (Fin.cons (newCellRep hl hJ a1) zs) := fun zs hzs =>
      liftOp1_opM_eval_coord hl (by omega) hJ₀ hJ τ b β1 hS3_is hm1 hzs
    let S1 : (Fin 1 → ℕ) → ℂ := fun n => liftOp1 (opM hl hJ₀ hJ τ b h β2) S2 (Fin.cons m2 n)
    have hS1_is : IsHsK s S1 := hsK_sliceAt_isHsK (liftOp1_hsK_bound (opM hl hJ₀ hJ τ b h β2) hBM (hopM β2) hS2_is).1 m2
    have hS1_eq : ∀ n : Fin 1 → ℕ, G3 (Fin.cons m2 (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) n m0) m1)) = S1 n := fun n => by
      unfold G3 S1 liftOp1; congr 1; funext p
      unfold G2r hsKReindex
      simp only [Fin.cons_succ]
      have harg : (Fin.cons (α := fun _ => ℕ) p (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) n m0) m1)) ∘ p4.symm =
          Fin.cons (α := fun _ => ℕ) m1 (Fin.snoc (α := fun _ => ℕ) (Fin.cons (α := fun _ => ℕ) p n : Fin 2 → ℕ) m0) := by funext j; fin_cases j <;> rfl
      rw [harg, hS2_eq]
    have hS1_ev : ∀ zs : Fin 1 → ℝ, (∀ j, zs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
        hsKEval lam S1 zs = ∑ a2 : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β2, a2) : ℝ) : ℂ) *
          ((orthoQHermite lam m2 (newCellRep hl hJ a2) : ℝ) : ℂ) *
          hsKEval lam S2 (Fin.cons (newCellRep hl hJ a2) zs) := fun zs hzs =>
      liftOp1_opM_eval_coord hl (by omega) hJ₀ hJ τ b β2 hS2_is hm2 hzs
    have hH4_eq : H4 idx.val = liftOp1 (opM hl hJ₀ hJ τ b h β3) S1 (Fin.cons m3 Fin.elim0) := by
      unfold H4 hsKReindex G4 liftOp1
      dsimp only [Function.comp_apply]
      have h0 : idx.val (p4.symm 0) = m3 := rfl
      rw [h0]; congr 1; funext p
      unfold G3r hsKReindex
      have harg : (Fin.cons (α := fun _ => ℕ) p (fun i : Fin 3 => idx.val (p4.symm i.succ))) ∘ p4.symm =
          Fin.cons (α := fun _ => ℕ) m2 (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) ![p] m0) m1) := by
        funext ⟨j, hj⟩
        match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp [p4, m0, m1, m2, Fin.cons]; rfl
      rw [harg, hS1_eq]
      exact congrArg S1 (funext fun i => by fin_cases i <;> rfl)
    rw [hH4_eq, ← hsKEval_fin0 lam (fun n : Fin 0 → ℕ => liftOp1 (opM hl hJ₀ hJ τ b h β3) S1 (Fin.cons m3 n)),
      liftOp1_opM_eval_coord hl (by omega) hJ₀ hJ τ b β3 hS1_is hm3 (fun j => j.elim0)]
    have hexp : (∑ a3 : Fin J, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β3, a3) : ℝ) : ℂ) *
          ((orthoQHermite lam m3 (newCellRep hl hJ a3) : ℝ) : ℂ) *
          hsKEval lam S1 (Fin.cons (newCellRep hl hJ a3) Fin.elim0)) =
        ∑ a3 : Fin J, ∑ a2 : Fin J, ∑ a1 : Fin J, ∑ a0 : Fin J, ∑ ai : Fin r → Fin J,
          ((((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β0, a0) : ℝ) : ℂ) *
           (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β1, a1) : ℝ) : ℂ) *
           (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β2, a2) : ℝ) : ℂ) *
           (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β3, a3) : ℝ) : ℂ) *
           ∏ q : Fin r, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β_int q, ai q) : ℝ) : ℂ)) *
          ((orthoQHermite lam m0 (newCellRep hl hJ a0) : ℝ) : ℂ) *
          ((orthoQHermite lam m1 (newCellRep hl hJ a1) : ℝ) : ℂ) *
          ((orthoQHermite lam m2 (newCellRep hl hJ a2) : ℝ) : ℂ) *
          ((orthoQHermite lam m3 (newCellRep hl hJ a3) : ℝ) : ℂ) *
          hsKEval lam F (fun q : Fin (r + 4) =>
            if hlt : q.val < r then newCellRep hl hJ (ai ⟨q.val, hlt⟩)
            else (![newCellRep hl hJ a0, newCellRep hl hJ a1, newCellRep hl hJ a2, newCellRep hl hJ a3] : Fin 4 → ℝ)
              ⟨q.val - r, by omega⟩) := by
      refine Finset.sum_congr rfl fun a3 _ => ?_
      rw [hS1_ev _ (fun j => by fin_cases j; exact newCellRep_mem hl hJ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [hS2_ev _ (fun j => by fin_cases j <;> exact newCellRep_mem hl hJ _), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [hS3_ev _ (fun j => by fin_cases j <;> exact newCellRep_mem hl hJ _), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      have heq4 : Fin.cons (newCellRep hl hJ a0) (Fin.cons (newCellRep hl hJ a1)
          (Fin.cons (newCellRep hl hJ a2) (Fin.cons (newCellRep hl hJ a3) Fin.elim0))) =
          ![newCellRep hl hJ a0, newCellRep hl hJ a1, newCellRep hl hJ a2, newCellRep hl hJ a3] := by
        funext j; fin_cases j <;> rfl
      rw [heq4, hF4.2.2 _ (fun j => by fin_cases j <;> exact newCellRep_mem hl hJ _),
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ai _ => by ring
    rw [hexp]
    let eA : (Fin J × Fin J × Fin J × Fin J × (Fin r → Fin J)) ≃ (Fin (r + 4) → Fin J) :=
      { toFun := fun ⟨a3, a2, a1, a0, ai⟩ q =>
          if hlt : q.val < r then ai ⟨q.val, hlt⟩
          else if q.val = r then a0
          else if q.val = r + 1 then a1
          else if q.val = r + 2 then a2
          else a3
        invFun := fun as => ⟨as ⟨r + 3, by omega⟩, as ⟨r + 2, by omega⟩, as ⟨r + 1, by omega⟩,
          as ⟨r, by omega⟩, fun q => as ⟨q.val, by omega⟩⟩
        left_inv := fun ⟨a3, a2, a1, a0, ai⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun q => ?_)))) <;> simp
        right_inv := fun as => funext fun q => by
          dsimp only; split_ifs with h1 h2 h3 h4
          · rfl
          · exact congrArg as (Fin.ext h2.symm)
          · exact congrArg as (Fin.ext h3.symm)
          · exact congrArg as (Fin.ext h4.symm)
          · have := q.isLt; exact congrArg as (Fin.ext (by dsimp only; omega)) }
    rw [← eA.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun a2 _ =>
      Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a0 _ =>
      Finset.sum_congr rfl fun ai _ => ?_
    have hprod_eq : (∏ q : Fin (r + 4), (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β q, eA (a3, a2, a1, a0, ai) q) : ℝ) : ℂ)) =
        (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β0, a0) : ℝ) : ℂ) *
        (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β1, a1) : ℝ) : ℂ) *
        (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β2, a2) : ℝ) : ℂ) *
        (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β3, a3) : ℝ) : ℂ) *
        ∏ q : Fin r, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β_int q, ai q) : ℝ) : ℂ) := by
      rw [Fin.prod_univ_add, Fin.prod_univ_four]
      have hl1 : (∏ i : Fin r, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β (Fin.castAdd 4 i), eA (a3, a2, a1, a0, ai) (Fin.castAdd 4 i)) : ℝ) : ℂ)) =
          ∏ q : Fin r, (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β_int q, ai q) : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun i _ => by
          have hc : Fin.castAdd 4 i = (⟨i.val, by omega⟩ : Fin (r + 4)) := Fin.ext rfl
          have hea : eA (a3, a2, a1, a0, ai) (Fin.castAdd 4 i) = ai i := by
            dsimp only [eA, Equiv.coe_fn_mk]; simp [i.isLt]
          rw [hea, hc]
      have hna0 : Fin.natAdd r (0 : Fin 4) = ⟨r, by omega⟩ := Fin.ext (by simp)
      have hna1 : Fin.natAdd r (1 : Fin 4) = ⟨r + 1, by omega⟩ := Fin.ext (by simp)
      have hna2 : Fin.natAdd r (2 : Fin 4) = ⟨r + 2, by omega⟩ := Fin.ext (by simp)
      have hna3 : Fin.natAdd r (3 : Fin 4) = ⟨r + 3, by omega⟩ := Fin.ext (by simp)
      rw [hl1, hna0, hna1, hna2, hna3]; dsimp only [eA, Equiv.coe_fn_mk, β0, β1, β2, β3]; simp; ring
    have harg_eq : (fun q : Fin (r + 4) =>
          if hlt : q.val < r then newCellRep hl hJ (ai ⟨q.val, hlt⟩)
          else (![newCellRep hl hJ a0, newCellRep hl hJ a1, newCellRep hl hJ a2, newCellRep hl hJ a3] : Fin 4 → ℝ)
            ⟨q.val - r, by omega⟩) =
        (fun q : Fin (r + 4) => newCellRep hl hJ (eA (a3, a2, a1, a0, ai) q)) := by
      funext q; dsimp only [eA, Equiv.coe_fn_mk]
      by_cases hlt : q.val < r
      · rw [dif_pos hlt, dif_pos hlt]
      · rw [dif_neg hlt, dif_neg hlt]
        have hqlt := q.isLt
        have hc : q.val = r ∨ q.val = r + 1 ∨ q.val = r + 2 ∨ q.val = r + 3 := by omega
        rcases hc with h | h | h | h <;>
          (simp only [h, show ∀ k, (r + k) - r = k by intro; omega]; norm_num; try (split_ifs <;> first | rfl | omega))
    rw [hprod_eq, harg_eq]; simp [eA, m0, m1, m2, m3]

/-- Componentwise `HsKJet2` lift of `fourCornerN_contract_bound` (for `c2` output in `HsHead s h`). -/
theorem fourCornerN_jet2_bound {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hs : 3 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} {B_N0 B_N : ℝ} (hBN0 : 0 ≤ B_N0) (hBN : 0 ≤ B_N)
    (hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
      hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G)
    (hopN : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b h G) ∧
      hs1Norm s (opN hl hJ₀ hJ τ b h G) ≤ B_N * hs2Norm s G)
    (r : ℕ) {F : HsKJet2 (2 * r + 8)} (hF : IsHsKJet2 s F) :
    ∃ H4 : HsKJet2 4,
      IsHsKJet2 s H4 ∧ hsKJet2Norm s H4 ≤ B_N ^ 4 * B_N0 ^ r * hsKJet2Norm s F ∧
      ∀ idx : HeadIdx4 h,
        (⟨H4.c0 idx.val, H4.c1 idx.val, H4.c2 idx.val⟩ : Jet2 ℂ) =
          let term (us : Fin (r + 4) → Fin J₀ × Fin J) : Jet2 ℂ :=
            (hsKJet2Eval lam F (fun j : Fin (2 * r + 8) =>
              if j.val % 2 = 0 then coarseCentroid hl hJ₀ (us ⟨j.val / 2, by omega⟩).1
              else newCellRep hl hJ (us ⟨j.val / 2, by omega⟩).2)).map
              (((∏ q : Fin (r + 4), ((wtPM_pos hl hJ₀ hJ τ b (us q) : ℝ) : ℂ)) *
                ((orthoQHermite lam (idx.val 0) (newCellRep hl hJ (us ⟨r, by omega⟩).2) : ℝ) : ℂ) *
                ((orthoQHermite lam (idx.val 1) (newCellRep hl hJ (us ⟨r + 1, by omega⟩).2) : ℝ) : ℂ) *
                ((orthoQHermite lam (idx.val 2) (newCellRep hl hJ (us ⟨r + 2, by omega⟩).2) : ℝ) : ℂ) *
                ((orthoQHermite lam (idx.val 3) (newCellRep hl hJ (us ⟨r + 3, by omega⟩).2) : ℝ) : ℂ)) * ·)
          ⟨∑ us, (term us).c0, ∑ us, (term us).c1, ∑ us, (term us).c2⟩ := by
  obtain ⟨H0, hH0_is, hH0_bd, hH0_ev⟩ := fourCornerN_contract_bound hl hs hJ₀ hJ hBN0 hBN hopN0 hopN r hF.1
  obtain ⟨H1, hH1_is, hH1_bd, hH1_ev⟩ := fourCornerN_contract_bound hl hs hJ₀ hJ hBN0 hBN hopN0 hopN r hF.2.1
  obtain ⟨H2, hH2_is, hH2_bd, hH2_ev⟩ := fourCornerN_contract_bound hl hs hJ₀ hJ hBN0 hBN hopN0 hopN r hF.2.2
  refine ⟨⟨H0, H1, H2⟩, ⟨hH0_is, hH1_is, hH2_is⟩, ?_, fun idx => ?_⟩
  · unfold hsKJet2Norm; dsimp only; linarith
  · ext
    · exact hH0_ev idx
    · exact hH1_ev idx
    · exact hH2_ev idx

/-- Componentwise `HsKJet2` lift of `fourCornerM_contract_bound`. -/
theorem fourCornerM_jet2_bound {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hs : 3 ≤ s)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} {B_M0 B_M : ℝ} (hBM0 : 0 ≤ B_M0) (hBM : 0 ≤ B_M)
    (hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
      hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f)
    (hopM : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b h α f) ∧
      hs1Norm s (opM hl hJ₀ hJ τ b h α f) ≤ B_M * hs1Norm s f)
    (r : ℕ) (β : Fin (r + 4) → Fin J₀) {F : HsKJet2 (r + 4)} (hF : IsHsKJet2 s F) :
    ∃ H4 : HsKJet2 4,
      IsHsKJet2 s H4 ∧ hsKJet2Norm s H4 ≤ B_M ^ 4 * B_M0 ^ r * hsKJet2Norm s F ∧
      ∀ idx : HeadIdx4 h,
        (⟨H4.c0 idx.val, H4.c1 idx.val, H4.c2 idx.val⟩ : Jet2 ℂ) =
          let term (as : Fin (r + 4) → Fin J) : Jet2 ℂ :=
            (hsKJet2Eval lam F (fun q : Fin (r + 4) => newCellRep hl hJ (as q))).map
              (((∏ q : Fin (r + 4), (((J₀ : ℝ) * wtPM_pos hl hJ₀ hJ τ b (β q, as q) : ℝ) : ℂ)) *
                ((orthoQHermite lam (idx.val 0) (newCellRep hl hJ (as ⟨r, by omega⟩)) : ℝ) : ℂ) *
                ((orthoQHermite lam (idx.val 1) (newCellRep hl hJ (as ⟨r + 1, by omega⟩)) : ℝ) : ℂ) *
                ((orthoQHermite lam (idx.val 2) (newCellRep hl hJ (as ⟨r + 2, by omega⟩)) : ℝ) : ℂ) *
                ((orthoQHermite lam (idx.val 3) (newCellRep hl hJ (as ⟨r + 3, by omega⟩)) : ℝ) : ℂ)) * ·)
          ⟨∑ as, (term as).c0, ∑ as, (term as).c1, ∑ as, (term as).c2⟩ := by
  obtain ⟨H0, hH0_is, hH0_bd, hH0_ev⟩ := fourCornerM_contract_bound hl hs hJ₀ hJ hBM0 hBM hopM0 hopM r β hF.1
  obtain ⟨H1, hH1_is, hH1_bd, hH1_ev⟩ := fourCornerM_contract_bound hl hs hJ₀ hJ hBM0 hBM hopM0 hopM r β hF.2.1
  obtain ⟨H2, hH2_is, hH2_bd, hH2_ev⟩ := fourCornerM_contract_bound hl hs hJ₀ hJ hBM0 hBM hopM0 hopM r β hF.2.2
  refine ⟨⟨H0, H1, H2⟩, ⟨hH0_is, hH1_is, hH2_is⟩, ?_, fun idx => ?_⟩
  · unfold hsKJet2Norm; dsimp only; linarith
  · ext
    · exact hH0_ev idx
    · exact hH1_ev idx
    · exact hH2_ev idx

/-- Exact bijection identifying `(u₀, u₁, u₂, u₃, aux₁, aux₂, aux₃, aux₄)` with
`xs : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Fin J₀ × Fin J` via `fourEdgeWord`. -/
def fourEdgeWordEquiv {J₀ J : ℕ} (hJ : 0 < J) (b₁ b₂ b₃ b₄ : Bool) :
    ((Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) × (Fin J₀ × Fin J) ×
      EdgeAux b₁ J₀ J × EdgeAux b₂ J₀ J × EdgeAux b₃ J₀ J × EdgeAux b₄ J₀ J) ≃
    (Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Fin J₀ × Fin J) :=
  let getAux (b : Bool) (start : ℕ) (hstart : start + lenB b ≤ fourEdgeLen b₁ b₂ b₃ b₄ + 1)
      (xs : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Fin J₀ × Fin J) : EdgeAux b J₀ J :=
    match b, hstart with
    | false, _ => PUnit.unit
    | true, h => (xs ⟨start + 1, by dsimp [lenB] at h; omega⟩, xs ⟨start + 2, by dsimp [lenB] at h; omega⟩)
  { toFun := fun ⟨u₀, u₁, u₂, u₃, a₁, a₂, a₃, a₄⟩ => fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄
    invFun := fun xs =>
      ⟨xs (corner0 b₁ b₂ b₃ b₄), xs (corner3 b₁ b₂ b₃ b₄), xs (corner2 b₁ b₂ b₃ b₄), xs (corner1 b₁ b₂ b₃ b₄),
       getAux b₁ (lenB b₄ + lenB b₃ + lenB b₂) (by rw [fourEdgeLen_succ]) xs,
       getAux b₂ (lenB b₄ + lenB b₃) (by rw [fourEdgeLen_succ]; omega) xs,
       getAux b₃ (lenB b₄) (by rw [fourEdgeLen_succ]; omega) xs,
       getAux b₄ 0 (by rw [fourEdgeLen_succ]; omega) xs⟩
    left_inv := fun ⟨u₀, u₁, u₂, u₃, a₁, a₂, a₃, a₄⟩ => by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
        (simp only [getAux, EdgeAux] at *; rfl)
    right_inv := fun xs => by
      cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> (funext i; fin_cases i <;> rfl) }

/-- Exact edge start-and-end indices in `Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1)` for edges `e : Fin 4`:
- `e = 0`: edge 4 (`u₀ → u₃`), start `corner0`, end `corner1`
- `e = 1`: edge 3 (`u₃ → u₂`), start `corner1`, end `corner2`
- `e = 2`: edge 2 (`u₂ → u₁`), start `corner2`, end `corner3`
- `e = 3`: edge 1 (`u₁ → u₀`), start `corner3`, end `corner0`. -/
def edgeStartPos (b₁ b₂ b₃ b₄ : Bool) : Fin 4 → Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1)
  | 0 => corner0 b₁ b₂ b₃ b₄
  | 1 => corner1 b₁ b₂ b₃ b₄
  | 2 => corner2 b₁ b₂ b₃ b₄
  | 3 => corner3 b₁ b₂ b₃ b₄

def edgeEndPos (b₁ b₂ b₃ b₄ : Bool) : Fin 4 → Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1)
  | 0 => corner1 b₁ b₂ b₃ b₄
  | 1 => corner2 b₁ b₂ b₃ b₄
  | 2 => corner3 b₁ b₂ b₃ b₄
  | 3 => corner0 b₁ b₂ b₃ b₄

def edgeBool (b₁ b₂ b₃ b₄ : Bool) : Fin 4 → Bool
  | 0 => b₄
  | 1 => b₃
  | 2 => b₂
  | 3 => b₁

/-- For an edge `e : Fin 4` with `edgeBool b₁ b₂ b₃ b₄ e = true`, the 4 positions `(l, a1, a2, r)` in
`Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1)`. -/
def edgeAuxPos (b₁ b₂ b₃ b₄ : Bool) (e : Fin 4) (he : edgeBool b₁ b₂ b₃ b₄ e = true) :
    Fin 4 → Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) :=
  have hlt : (edgeStartPos b₁ b₂ b₃ b₄ e).val + 2 < fourEdgeLen b₁ b₂ b₃ b₄ + 1 := by
    fin_cases e <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
      simp_all [edgeBool, edgeStartPos, corner0, corner1, corner2, corner3, fourEdgeLen, lenB]
  ![edgeStartPos b₁ b₂ b₃ b₄ e,
    ⟨(edgeStartPos b₁ b₂ b₃ b₄ e).val + 1, by omega⟩,
    ⟨(edgeStartPos b₁ b₂ b₃ b₄ e).val + 2, hlt⟩,
    edgeEndPos b₁ b₂ b₃ b₄ e]

private theorem edgeStartPos_ne_edgeEndPos_krew {b₁ b₂ b₃ b₄ : Bool}
    {T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)} (hD : DistinctCorners b₁ b₂ b₃ b₄ T)
    (e : Fin 4) :
    krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e) ≠ krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e) := by
  fin_cases e
  · exact fun h => hD.1 ((krewIdx_eq_iff T _ _).mp h)
  · exact fun h => hD.2.2.2.1 ((krewIdx_eq_iff T _ _).mp h)
  · exact fun h => hD.2.2.2.2.2 ((krewIdx_eq_iff T _ _).mp h)
  · exact fun h => hD.2.2.1 ((krewIdx_eq_iff T _ _).mp h.symm)

private theorem distinctCorners_krew_dist {b₁ b₂ b₃ b₄ : Bool}
    {T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)} (hD : DistinctCorners b₁ b₂ b₃ b₄ T) :
    let c0 := krewIdx T (corner0 b₁ b₂ b₃ b₄)
    let c1 := krewIdx T (corner3 b₁ b₂ b₃ b₄)
    let c2 := krewIdx T (corner2 b₁ b₂ b₃ b₄)
    let c3 := krewIdx T (corner1 b₁ b₂ b₃ b₄)
    c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 :=
  ⟨fun h => hD.2.2.1 ((krewIdx_eq_iff T _ _).mp h),
   fun h => hD.2.1 ((krewIdx_eq_iff T _ _).mp h),
   fun h => hD.1 ((krewIdx_eq_iff T _ _).mp h),
   fun h => hD.2.2.2.2.2 ((krewIdx_eq_iff T _ _).mp h.symm),
   fun h => hD.2.2.2.2.1 ((krewIdx_eq_iff T _ _).mp h.symm),
   fun h => hD.2.2.2.1 ((krewIdx_eq_iff T _ _).mp h.symm)⟩

private theorem hsNorm_le_of_entry_le {s h : ℕ} (f : HeadIdx4 h → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ idx : HeadIdx4 h, ‖f idx‖ ≤ B) :
    hsNorm s f ≤ ((h : ℝ) + 1) ^ (4 * s + 2) * B := by
  have hle_h : ∀ (idx : HeadIdx4 h) (j : Fin 4), idx.val j ≤ h := fun idx j => by
    have hsum : idx.val 0 + idx.val 1 + idx.val 2 + idx.val 3 ≤ h := mem_headIdx4Finset_iff.mp idx.2
    fin_cases j
    · change idx.val 0 ≤ h; omega
    · change idx.val 1 ≤ h; omega
    · change idx.val 2 ≤ h; omega
    · change idx.val 3 ≤ h; omega
  have hwt : ∀ idx : HeadIdx4 h, (stdWeight s idx.val) ^ 2 ≤ ((h : ℝ) + 1) ^ (8 * s) := fun idx => by
    unfold stdWeight
    rw [← Finset.prod_pow]
    have hle : ∀ j : Fin 4, (((idx.val j : ℝ) + 1) ^ s) ^ 2 ≤ ((h : ℝ) + 1) ^ (2 * s) := fun j => by
      rw [← pow_mul, mul_comm s 2]
      have hcast : (idx.val j : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr (hle_h idx j)
      exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * s)
    calc ∏ j : Fin 4, (((idx.val j : ℝ) + 1) ^ s) ^ 2
        ≤ ∏ _j : Fin 4, ((h : ℝ) + 1) ^ (2 * s) := Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => hle j)
      _ = ((h : ℝ) + 1) ^ (8 * s) := by simp [← pow_mul]; ring
  have hcard : (Fintype.card (HeadIdx4 h) : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
    let emb : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun idx j => ⟨idx.val j, Nat.lt_succ_of_le (hle_h idx j)⟩
    have hinj : Function.Injective emb := fun a b hab =>
      Subtype.ext (funext fun j => congrArg Fin.val (congrFun hab j))
    have hle_nat : Fintype.card (HeadIdx4 h) ≤ (h + 1) ^ 4 := by
      have h1 := Fintype.card_le_of_injective emb hinj
      simpa [Fintype.card_fun, Fintype.card_fin] using h1
    exact_mod_cast hle_nat
  have hsq : hsNormSq s f ≤ (((h : ℝ) + 1) ^ (4 * s + 2) * B) ^ 2 := by
    unfold hsNormSq
    calc ∑ idx : HeadIdx4 h, (stdWeight s idx.val) ^ 2 * ‖f idx‖ ^ 2
        ≤ ∑ _idx : HeadIdx4 h, ((h : ℝ) + 1) ^ (8 * s) * B ^ 2 :=
          Finset.sum_le_sum fun idx _ =>
            mul_le_mul (hwt idx) (pow_le_pow_left₀ (norm_nonneg _) (hf idx) 2) (sq_nonneg _) (by positivity)
      _ = (Fintype.card (HeadIdx4 h) : ℝ) * (((h : ℝ) + 1) ^ (8 * s) * B ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((h : ℝ) + 1) ^ 4 * (((h : ℝ) + 1) ^ (8 * s) * B ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (((h : ℝ) + 1) ^ (4 * s + 2) * B) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) hB))

/-- **Diagonal Weight Bound (`¬ EdgeDisj` subset):**
for any `c_l ≠ c_r` in `Fin K` and `β : Fin K → Fin J₀`,
`∑_{as : as c_l = as c_r} ∏ c, wtPM_pos (β c, as c) ≤ J⁻¹ * J₀^{-(K - 1)}`! -/
private theorem sum_wtPM_pos_diag_le {lam : ℝ} (hl : 0 < lam) {J₀ J K : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 < b)
    (c_l c_r : Fin K) (hne : c_l ≠ c_r) (β : Fin K → Fin J₀) :
    ∑ as ∈ Finset.univ.filter (fun as : Fin K → Fin J => as c_l = as c_r),
        ∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (β c, as c) ≤
      (J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ ^ (K - 1) := by
  have hK1 : 1 ≤ K := by have := c_l.isLt; omega
  let S : Finset (Fin K) := Finset.univ.erase c_r
  have hScard : S.card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c_r), Finset.card_univ, Fintype.card_fin]
  have hcl_mem : c_l ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  let eDiag : (S → Fin J) ≃ {as : Fin K → Fin J // as c_l = as c_r} :=
    { toFun := fun g =>
        ⟨fun c => if hc : c = c_r then g ⟨c_l, hcl_mem⟩ else g ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩,
         by simp [hne]⟩
      invFun := fun as s => as.1 s.val
      left_inv := fun g => funext fun s => by
        have hne' : s.val ≠ c_r := (Finset.mem_erase.mp s.2).1
        simp [hne']
      right_inv := fun as => Subtype.ext (funext fun c => by
        by_cases hc : c = c_r
        · subst hc; simp [as.2]
        · simp [hc]) }
  rw [Finset.sum_subtype (Finset.univ.filter fun as : Fin K → Fin J => as c_l = as c_r)
    (p := fun as : Fin K → Fin J => as c_l = as c_r)
    (fun _ => by simp) (fun as => ∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (β c, as c))]
  rw [← eDiag.sum_comp]
  have hterm : ∀ g : S → Fin J,
      (∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (β c, (eDiag g).1 c)) ≤
      (J : ℝ)⁻¹ * ∏ s : S, wtPM_pos hl hJ₀ hJ τ b (β s.val, g s) := fun g => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c_r)]
    have hprod_S : (∏ c ∈ S, wtPM_pos hl hJ₀ hJ τ b (β c, (eDiag g).1 c)) =
        ∏ s : S, wtPM_pos hl hJ₀ hJ τ b (β s.val, g s) := by
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hne' : s.val ≠ c_r := (Finset.mem_erase.mp s.2).1
      simp [eDiag, hne']
    rw [hprod_S]
    exact mul_le_mul_of_nonneg_right (wtPM_pos_le_inv_J hl hJ₀ hJ hτ hb _)
      (Finset.prod_nonneg fun s _ => wtPM_pos_nonneg hl hJ₀ hJ hτ hb _)
  calc ∑ g : S → Fin J, ∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (β c, (eDiag g).1 c)
      ≤ ∑ g : S → Fin J, (J : ℝ)⁻¹ * ∏ s : S, wtPM_pos hl hJ₀ hJ τ b (β s.val, g s) :=
        Finset.sum_le_sum fun g _ => hterm g
    _ = (J : ℝ)⁻¹ * ∑ g : S → Fin J, ∏ s : S, wtPM_pos hl hJ₀ hJ τ b (β s.val, g s) := (Finset.mul_sum _ _ _).symm
    _ = (J : ℝ)⁻¹ * ∏ s : S, ∑ a : Fin J, wtPM_pos hl hJ₀ hJ τ b (β s.val, a) := by
        rw [Fintype.prod_sum]
    _ ≤ (J : ℝ)⁻¹ * ∏ _s : S, (J₀ : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod
          (fun s _ => Finset.sum_nonneg fun a _ => wtPM_pos_nonneg hl hJ₀ hJ hτ hb _) fun s _ => ?_) (by positivity)
        rw [wtPM_pos_sum_fine_eq hl hJ₀ hJ hτ hb (β s.val)]
        exact mul_le_of_le_one_left (by positivity) (by linarith [Real.exp_pos (-τ)])
    _ = (J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ ^ (K - 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hScard]

/-- Standalone diagonal-mask union bound for `Fin K → Fin J₀ × Fin J` sums, with plain free `K : ℕ`. -/
private lemma diag_mask_entry_bound {lam : ℝ} (hl : 0 < lam) {J₀ J K : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hK1 : 1 ≤ K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hb : 0 < b)
    (cl cr : Fin 4 → Fin K) (hne : ∀ e : Fin 4, cl e ≠ cr e)
    (cellW : (Fin K → Fin J₀ × Fin J) → ℂ)
    (cumW : (Fin K → Fin J₀) → ℂ)
    (diffVal : (Fin K → Fin J₀ × Fin J) → ℂ)
    (M_cell M_diff M_krew : ℝ)
    (hMcell : 0 ≤ M_cell) (hMdiff : 0 ≤ M_diff)
    (hcell : ∀ zs, ‖cellW zs‖ ≤ M_cell)
    (hdiff : ∀ zs, ‖diffVal zs‖ ≤ M_diff)
    (hzero : ∀ zs, (∀ e : Fin 4, zs (cl e) ≠ zs (cr e)) → diffVal zs = 0)
    (hcum : (J₀ : ℝ)⁻¹ ^ K * ∑ β : Fin K → Fin J₀, ‖cumW β‖ ≤ M_krew) :
    ‖∑ zs : Fin K → Fin J₀ × Fin J,
        (cellW zs * cumW (fun c => (zs c).1) *
          ∏ c : Fin K, ((wtPM_pos hl hJ₀ hJ τ b (zs c) : ℝ) : ℂ)) * diffVal zs‖ ≤
      4 * M_cell * M_diff * M_krew * (J₀ : ℝ) * (J : ℝ)⁻¹ := by
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hJp : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hCfac_nn : 0 ≤ M_cell * M_diff := mul_nonneg hMcell hMdiff
  let term (zs : Fin K → Fin J₀ × Fin J) : ℂ :=
    (cellW zs * cumW (fun c => (zs c).1) *
      ∏ c : Fin K, ((wtPM_pos hl hJ₀ hJ τ b (zs c) : ℝ) : ℂ)) * diffVal zs
  have hzero_term : ∀ zs, (∀ e : Fin 4, zs (cl e) ≠ zs (cr e)) → term zs = 0 := fun zs hall => by
    dsimp only [term]; rw [hzero zs hall, mul_zero]
  let eP : (Fin K → Fin J₀) × (Fin K → Fin J) ≃ (Fin K → Fin J₀ × Fin J) :=
    { toFun := fun ⟨β, as⟩ q => (β q, as q)
      invFun := fun zs => (fun q => (zs q).1, fun q => (zs q).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hpow_J0 : (J₀ : ℝ)⁻¹ ^ (K - 1) = (J₀ : ℝ) * (J₀ : ℝ)⁻¹ ^ K := by
    conv_rhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one, ← mul_assoc, mul_inv_cancel₀ hJ₀p.ne', one_mul]
  have hsingle_e : ∀ e : Fin 4,
      ∑ zs ∈ Finset.univ.filter (fun zs : Fin K → Fin J₀ × Fin J => zs (cl e) = zs (cr e)), ‖term zs‖ ≤
        M_cell * M_diff * M_krew * (J₀ : ℝ) * (J : ℝ)⁻¹ := fun e => by
    have hle_as : ∑ zs ∈ Finset.univ.filter (fun zs : Fin K → Fin J₀ × Fin J => zs (cl e) = zs (cr e)), ‖term zs‖ ≤
        ∑ β : Fin K → Fin J₀, M_cell * M_diff * ‖cumW β‖ *
          ∑ as ∈ Finset.univ.filter (fun as : Fin K → Fin J => as (cl e) = as (cr e)),
            ∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (β c, as c) := by
      have hsub_u : Finset.univ.filter (fun zs : Fin K → Fin J₀ × Fin J => zs (cl e) = zs (cr e)) ⊆
          Finset.univ.filter (fun zs : Fin K → Fin J₀ × Fin J => (zs (cl e)).2 = (zs (cr e)).2) := fun zs hzs => by
        rw [Finset.mem_filter] at hzs ⊢; exact ⟨hzs.1, congrArg Prod.snd hzs.2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => norm_nonneg _).trans ?_
      rw [Finset.sum_filter]
      trans ∑ q : (Fin K → Fin J₀) × (Fin K → Fin J),
          if q.2 (cl e) = q.2 (cr e) then
            M_cell * M_diff * ‖cumW q.1‖ * ∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (q.1 c, q.2 c)
          else 0
      · rw [← eP.sum_comp]
        refine Finset.sum_le_sum fun q _ => ?_
        simp only [eP, Equiv.coe_fn_mk]
        split_ifs with hq
        · dsimp only [term]
          rw [norm_mul, norm_mul, norm_mul, norm_prod]
          have hp_eq : (∏ c : Fin K, ‖((wtPM_pos hl hJ₀ hJ τ b (q.1 c, q.2 c) : ℝ) : ℂ)‖) =
              ∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (q.1 c, q.2 c) :=
            Finset.prod_congr rfl fun c _ => by
              rw [Complex.norm_real, Real.norm_of_nonneg (wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _)]
          rw [hp_eq]
          have h1 := hcell (fun c => (q.1 c, q.2 c))
          have h2 := hdiff (fun c => (q.1 c, q.2 c))
          have hwnn : 0 ≤ ∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (q.1 c, q.2 c) :=
            Finset.prod_nonneg fun _ _ => wtPM_pos_nonneg hl hJ₀ hJ hτ0 hb _
          calc ‖cellW (fun c => (q.1 c, q.2 c))‖ * ‖cumW q.1‖ *
                (∏ c, wtPM_pos hl hJ₀ hJ τ b (q.1 c, q.2 c)) * ‖diffVal (fun c => (q.1 c, q.2 c))‖
              ≤ M_cell * ‖cumW q.1‖ * (∏ c, wtPM_pos hl hJ₀ hJ τ b (q.1 c, q.2 c)) * M_diff :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hwnn)
                    h2 (norm_nonneg _) (mul_nonneg (mul_nonneg hMcell (norm_nonneg _)) hwnn)
            _ = _ := by ring
        · exact le_rfl
      · rw [Fintype.sum_prod_type]
        refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
        rw [Finset.mul_sum, Finset.sum_filter]
    refine hle_as.trans ?_
    calc ∑ β : Fin K → Fin J₀, M_cell * M_diff * ‖cumW β‖ *
            ∑ as ∈ Finset.univ.filter (fun as : Fin K → Fin J => as (cl e) = as (cr e)),
              ∏ c : Fin K, wtPM_pos hl hJ₀ hJ τ b (β c, as c)
        ≤ ∑ β : Fin K → Fin J₀, M_cell * M_diff * ‖cumW β‖ * ((J : ℝ)⁻¹ * (J₀ : ℝ)⁻¹ ^ (K - 1)) :=
          Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left
            (sum_wtPM_pos_diag_le hl hJ₀ hJ hτ0 hb (cl e) (cr e) (hne e) β) (mul_nonneg hCfac_nn (norm_nonneg _))
      _ = M_cell * M_diff * ((J₀ : ℝ)⁻¹ ^ K * ∑ β : Fin K → Fin J₀, ‖cumW β‖) * (J₀ : ℝ) * (J : ℝ)⁻¹ := by
          rw [hpow_J0, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => by ring
      _ ≤ M_cell * M_diff * M_krew * (J₀ : ℝ) * (J : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcum hCfac_nn) hJ₀p.le)
            (inv_nonneg.mpr hJp.le)
  calc ‖∑ zs : Fin K → Fin J₀ × Fin J, term zs‖
      ≤ ∑ zs : Fin K → Fin J₀ × Fin J, ‖term zs‖ := norm_sum_le _ _
    _ ≤ ∑ zs : Fin K → Fin J₀ × Fin J, ∑ e : Fin 4, if zs (cl e) = zs (cr e) then ‖term zs‖ else 0 := by
        refine Finset.sum_le_sum fun zs _ => ?_
        by_cases hex : ∃ e : Fin 4, zs (cl e) = zs (cr e)
        · obtain ⟨e, he⟩ := hex
          have hle := Finset.single_le_sum (s := Finset.univ)
            (f := fun e' : Fin 4 => if zs (cl e') = zs (cr e') then ‖term zs‖ else 0)
            (fun e' _ => by dsimp only; split_ifs; exact norm_nonneg _; exact le_rfl) (Finset.mem_univ e)
          dsimp only at hle
          rwa [if_pos he] at hle
        · push_neg at hex
          rw [hzero_term zs hex, norm_zero]
          exact Finset.sum_nonneg fun e' _ => by split_ifs <;> exact le_rfl
    _ = ∑ e : Fin 4, ∑ zs ∈ Finset.univ.filter (fun zs => zs (cl e) = zs (cr e)), ‖term zs‖ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _e : Fin 4, (M_cell * M_diff * M_krew * (J₀ : ℝ) * (J : ℝ)⁻¹) :=
        Finset.sum_le_sum fun e _ => hsingle_e e
    _ = 4 * M_cell * M_diff * M_krew * (J₀ : ℝ) * (J : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 4000000 in
/-- **Generic Single-Cactus `DistinctCorners` Unmasked `HsKJet2` Contraction + Diagonal Mask Error:**
for fixed `(b₁, b₂, b₃, b₄ : Bool)` and `T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)` with
`DistinctCorners b₁ b₂ b₃ b₄ T`, constructs:
- an explicit `Jet2 ℂ` coordinate jet `J_T idx` satisfying `HasJet2At` of the `T`-term of
  `elemFlatFourCycleCoordPred` along `t ↦ ξ + t • v`, AND
- a uniform `hsNorm s` bound on `fun idx => (J_T idx).c2` of the form:
  `C_main_T * B_N^4 * B_N0^r + C_err_T * (1 + B_M)^4 * (1 + B_M0)^{r + 4} * (ε_arr + J₀ d₀²) + C_diag_T * (h + 1)^{4s+2} * J₀ * J⁻¹`! -/
theorem distinctCactus_jet2_bound {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s)
    (b₁ b₂ b₃ b₄ : Bool) (T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1))
    (hD : DistinctCorners b₁ b₂ b₃ b₄ T)
    (M_sym C_sym δ_sym : ℝ) (hMs : 0 < M_sym) (hCs : 0 < C_sym) (hδs : 0 < δ_sym) :
    ∃ C_main C_err C_diag : ℝ, 0 < C_main ∧ 0 < C_err ∧ 0 < C_diag ∧
      ∀ {J₀ J h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
        1 ≤ τ → 0 < b → τ * b ≤ 1 →
        ∀ (m : List (Fin J₀) → ℂ)
          (_hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
          (_hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
          {B_N0 B_N B_M0 B_M : ℝ}
          (_hBN0 : 0 ≤ B_N0) (_hBN : 0 ≤ B_N) (_hBM0 : 0 ≤ B_M0) (_hBM : 0 ≤ B_M)
          (_hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
            hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G)
          (_hopN : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b h G) ∧
            hs1Norm s (opN hl hJ₀ hJ τ b h G) ≤ B_N * hs2Norm s G)
          (_hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
            hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f)
          (_hopM : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b h α f) ∧
            hs1Norm s (opM hl hJ₀ hJ τ b h α f) ≤ B_M * hs1Norm s f)
          (ξ v : HsHead s h) (_hξ : ‖ξ‖ ≤ 1) (_hv : ‖v‖ ≤ 1)
          (alphaNat betaNat : HsKJet2 4) (alphaErr betaErr : Fin J₀ → Fin J₀ → HsKJet2 2),
          let ε₂ := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
          let p := wtPM_pos hl hJ₀ hJ τ b
          let sd := flatSymData hl (s := s) (h := h) hJ p m
          (1 + B_M0) ^ 4 * ε₂ ≤ δ_sym →
          IsHsKJet2 s alphaNat → hsKJet2Norm s alphaNat ≤ M_sym →
          IsHsKJet2 s betaNat → hsKJet2Norm s betaNat ≤ M_sym →
          (∀ α_u α_v, IsHsKJet2 s (alphaErr α_u α_v) ∧ hsKJet2Norm s (alphaErr α_u α_v) ≤ C_sym * (1 + B_M0) ^ 4 * ε₂) →
          (∀ α_u α_v, IsHsKJet2 s (betaErr α_u α_v) ∧ hsKJet2Norm s (betaErr α_u α_v) ≤ C_sym * (1 + B_M0) ^ 4 * ε₂) →
          (∀ u w : Fin J₀ × Fin J, u ≠ w →
            HasJet2At (fun t : ℝ => symAlpha sd (ξ + t • v) u w)
              ((hsKJet2Eval lam alphaNat ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
               (hsKJet2Eval lam (alphaErr u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2])) ∧
            HasJet2At (fun t : ℝ => symBeta sd (ξ + t • v) u w)
              ((hsKJet2Eval lam betaNat ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
               (hsKJet2Eval lam (betaErr u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]))) →
          ∃ Jhat : HeadIdx4 h → Jet2 ℂ,
            (∀ idx : HeadIdx4 h,
              HasJet2At (fun t : ℝ =>
                ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
                  cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
                  ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) u₀ u₃ aux₄ *
                  ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) u₃ u₂ aux₃ *
                  ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) u₂ u₁ aux₂ *
                  ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) u₁ u₀ aux₁ *
                  (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
                   ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod))
                (Jhat idx)) ∧
            hsNorm s (fun idx => (Jhat idx).c2) ≤
              C_main * B_N ^ 4 * B_N0 ^ (krewLen T - 4) +
              C_err * B_M ^ 4 * B_M0 ^ (krewLen T - 4) * (1 + B_M0) ^ 4 * ε₂ +
              C_diag * ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹ := by
  have hs2 : 2 ≤ s := by omega
  let K := krewLen T
  have hdist := distinctCorners_krew_dist hD
  dsimp only at hdist
  let c0 := krewIdx T (corner0 b₁ b₂ b₃ b₄)
  let c1 := krewIdx T (corner3 b₁ b₂ b₃ b₄)
  let c2 := krewIdx T (corner2 b₁ b₂ b₃ b₄)
  let c3 := krewIdx T (corner1 b₁ b₂ b₃ b₄)
  let e4 : Fin ((K - 4) + 4) ≃ Fin K := fourPinEquiv c0 c1 c2 c3 hdist
  let r := K - 4
  have hK4 : 4 ≤ K := by
    have hcard : ({c0, c1, c2, c3} : Finset (Fin K)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [c0, c1, c2, c3, hdist.1, hdist.2.1, hdist.2.2.1]),
        Finset.card_insert_of_notMem (by simp [c1, c2, c3, hdist.2.2.2.1, hdist.2.2.2.2.1]),
        Finset.card_insert_of_notMem (by simp [c2, c3, hdist.2.2.2.2.2]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({c0, c1, c2, c3} : Finset (Fin K))
    rw [hcard, Fintype.card_fin] at hle; exact hle
  have hr4 : r + 4 = K := by dsimp only [r]; omega
  have hlen12 : fourEdgeLen b₁ b₂ b₃ b₄ + 1 ≤ 12 := by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
  obtain ⟨M_G4, hMG4, hG4_is, hG4_le, hG4_ev⟩ := gKernel4HsK_spec hl hs
  obtain ⟨C_dress, hCd, hdress⟩ := dressedHead4Jet2_spec hl hs
  obtain ⟨M_cumT, hMcumT, hcumHsK_is, hcumHsK_le, hcumHsK_ev⟩ := cumulantProdFlatHsK_spec hl hs T
  obtain ⟨C_krew, M_krew, hCkrew, hMkrew, hkrew_bds⟩ := cumulantProdFlat_sub_cent_krew_bounds hl
  have hBq := qHermiteConst_pos hl
  have hA1 := hs1AlgConst_pos hl s
  have hA_ge1 : 1 ≤ hs1AlgConst lam s := by
    unfold hs1AlgConst
    have hBq1 : 1 ≤ qHermiteConst lam := by
      have h0 := orthoQHermite_abs_le hl 0 (show (0 : ℝ) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) by
        have := (bohr_raw_radius_lt_wall hl).1; exact ⟨by linarith, by linarith⟩)
      simpa [orthoQHermite_zero] using h0
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 3) := one_le_pow₀ (by norm_num)
    nlinarith
  let Fz2 : ℝ := (Real.sqrt 2 * qHermiteConst lam) ^ 2
  have hFz2 : 0 < Fz2 := by dsimp only [Fz2]; positivity
  let K_N : ℝ := hsKAlgConst lam s (2 * r + 8)
  let K_M : ℝ := hsKAlgConst lam s (r + 4)
  have hKN : 0 < K_N := hsKAlgConst_pos hl s (2 * r + 8)
  have hKM : 0 < K_M := hsKAlgConst_pos hl s (r + 4)
  let P4 : ℝ := (hs1AlgConst lam s) ^ 4
  let P2 : ℝ := (hs1AlgConst lam s) ^ 2
  let PK : ℝ := (hs1AlgConst lam s) ^ K
  let D_bd : ℝ := 1 + P4 * (2 * C_dress)
  have hD_bd : 0 < D_bd := by dsimp only [D_bd, P4]; positivity
  let M_edge_N : ℝ := K_N * (P4 * (4 * M_sym)) * D_bd
  have hMeN : 0 < M_edge_N := by dsimp only [M_edge_N, P4]; positivity
  let C_main_v : ℝ := K_N ^ 5 * (PK * M_cumT) * (P4 * M_G4) * M_edge_N ^ 4
  let M_edge_M : ℝ := K_M * (P2 * (4 * Fz2 * M_sym)) * D_bd
  let M_edge_E : ℝ := K_M * (P2 * (4 * C_sym)) * D_bd
  let M_edge_max : ℝ := max M_edge_M (M_edge_E * δ_sym)
  have hMeM : 0 < M_edge_M := by dsimp only [M_edge_M, P2]; positivity
  have hMeE : 0 < M_edge_E := by dsimp only [M_edge_E, P2]; positivity
  have hMemax : 0 < M_edge_max := lt_of_lt_of_le hMeM (le_max_left _ _)
  let C_err_cum : ℝ := K_M ^ 4 * (P4 * M_G4) * M_edge_M ^ 4 * C_krew
  let C_err_sym : ℝ := 16 * (K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E) * M_krew
  let C_err_v : ℝ := C_err_cum + C_err_sym
  -- Pointwise sumNorm bound for diagonal mask removal:
  let Fz4 : ℝ := (Real.sqrt 2 * qHermiteConst lam) ^ 4
  let S_pt : ℝ := 1 + 4 * (Fz4 * M_sym + Fz2 * C_sym * δ_sym)
  let D_pt : ℝ := 1 + Fz4 * (2 * C_dress)
  let E_pt : ℝ := S_pt * D_pt
  let C_diag_v : ℝ := 4 * (Fz4 * M_G4 * qHermiteConst lam ^ 4) * (2 * E_pt ^ 4) * M_krew
  refine ⟨C_main_v, C_err_v, C_diag_v, by positivity, by positivity, by positivity,
    fun {J₀ J h} hJ₀ hJ {τ b} hτ hb hθ1 m hm1 hdisc_le1 {B_N0 B_N B_M0 B_M}
      hBN0 hBN hBM0 hBM hopN0 hopN hopM0 hopM ξ v hξ hv
      alphaNat betaNat alphaErr betaErr hε_small
      hαn_is hαn_bd hβn_is hβn_bd hαe hβe hjet_sym => ?_⟩
  let ε₂ := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
  let p := wtPM_pos hl hJ₀ hJ τ b
  let sd := flatSymData hl (s := s) (h := h) hJ p m
  have hτ0 : 0 ≤ τ := by linarith
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hJp : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ₀_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
  have hε₂_nn : 0 ≤ ε₂ := add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (mul_nonneg hJ₀p.le (sq_nonneg _))
  -- Step 1: Rewrite the `T`-term sum via `fourEdgeWordEquiv` and Kreweras collapse onto `zs : Fin K → Fin J₀ × Fin J`!
  let edgeSymNat (e : Fin 4) : HsKJet2 4 :=
    if edgeBool b₁ b₂ b₃ b₄ e then hsKJet2Smul 4 betaNat else alphaNat
  let edgeSymErr (e : Fin 4) (α_u α_v : Fin J₀) : HsKJet2 2 :=
    if edgeBool b₁ b₂ b₃ b₄ e then hsKJet2Smul 4 (betaErr α_u α_v) else alphaErr α_u α_v
  have hSn_is : ∀ e : Fin 4, IsHsKJet2 s (edgeSymNat e) ∧ hsKJet2Norm s (edgeSymNat e) ≤ 4 * M_sym := fun e => by
    dsimp only [edgeSymNat]; split_ifs
    · have hsm := hsKJet2_smul s 4 hβn_is; rw [hsm.2, Complex.norm_ofNat]; exact ⟨hsm.1, by linarith⟩
    · exact ⟨hαn_is, by linarith⟩
  have hSe_is : ∀ e : Fin 4, ∀ α_u α_v, IsHsKJet2 s (edgeSymErr e α_u α_v) ∧
      hsKJet2Norm s (edgeSymErr e α_u α_v) ≤ 4 * C_sym * (1 + B_M0) ^ 4 * ε₂ := fun e α_u α_v => by
    dsimp only [edgeSymErr]; split_ifs
    · have hsm := hsKJet2_smul s 4 (hβe α_u α_v).1; rw [hsm.2, Complex.norm_ofNat]
      exact ⟨hsm.1, by linarith [(hβe α_u α_v).2]⟩
    · exact ⟨(hαe α_u α_v).1, by
        have hnn : 0 ≤ C_sym * (1 + B_M0) ^ 4 * ε₂ := by positivity
        linarith [(hαe α_u α_v).2]⟩
  -- Define actual masked edge jet AND unmasked edge jet at `zs : Fin K → Fin J₀ × Fin J`:
  let edgeDressJet (e : Fin 4) (zs : Fin K → Fin J₀ × Fin J) : Jet2 ℂ :=
    if he : edgeBool b₁ b₂ b₃ b₄ e = true then
      hsKJet2Eval lam (dressedHead4Jet2 hl ξ v)
        (fun j : Fin 4 => newCellRep hl hJ (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))).2)
    else Jet2.const 1
  let edgeUnmaskedJet (e : Fin 4) (zs : Fin K → Fin J₀ × Fin J) : Jet2 ℂ :=
    let u := zs (krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e))
    let w := zs (krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e))
    ((hsKJet2Eval lam (edgeSymNat e) ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1,
        newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
     (hsKJet2Eval lam (edgeSymErr e u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2])).mul
      (edgeDressJet e zs)
  let edgeMaskedJet (e : Fin 4) (zs : Fin K → Fin J₀ × Fin J) : Jet2 ℂ :=
    let u := zs (krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e))
    let w := zs (krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e))
    if u = w then
      if edgeBool b₁ b₂ b₃ b₄ e then Jet2.const 0 else Jet2.const 1
    else edgeUnmaskedJet e zs
  let prod4Jet (f : Fin 4 → Jet2 ℂ) : Jet2 ℂ :=
    ((f 0).mul (f 1)).mul ((f 2).mul (f 3))
  let cornerWeight (idx : HeadIdx4 h) (zs : Fin K → Fin J₀ × Fin J) : ℂ :=
    cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) (zs c0) (zs c1) (zs c2) (zs c3) *
    cumulantProdFlat J₀ m T (fun i => (zs (krewIdx T i)).1) *
    ∏ c : Fin K, ((p (zs c) : ℝ) : ℂ)
  let J_mask (idx : HeadIdx4 h) : Jet2 ℂ :=
    ⟨∑ zs : Fin K → Fin J₀ × Fin J, cornerWeight idx zs * (prod4Jet (fun e => edgeMaskedJet e zs)).c0,
     ∑ zs : Fin K → Fin J₀ × Fin J, cornerWeight idx zs * (prod4Jet (fun e => edgeMaskedJet e zs)).c1,
     ∑ zs : Fin K → Fin J₀ × Fin J, cornerWeight idx zs * (prod4Jet (fun e => edgeMaskedJet e zs)).c2⟩
  let J_unmask (idx : HeadIdx4 h) : Jet2 ℂ :=
    ⟨∑ zs : Fin K → Fin J₀ × Fin J, cornerWeight idx zs * (prod4Jet (fun e => edgeUnmaskedJet e zs)).c0,
     ∑ zs : Fin K → Fin J₀ × Fin J, cornerWeight idx zs * (prod4Jet (fun e => edgeUnmaskedJet e zs)).c1,
     ∑ zs : Fin K → Fin J₀ × Fin J, cornerWeight idx zs * (prod4Jet (fun e => edgeUnmaskedJet e zs)).c2⟩
  -- Step 1A: Prove `HasJet2At` of the `T`-term equals `J_mask idx` for every `idx`!
  have hHasJet_mask : ∀ idx : HeadIdx4 h,
      HasJet2At (fun t : ℝ =>
        ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
          cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
          ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) u₃ u₂ aux₃ *
          ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) u₂ u₁ aux₂ *
          ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) u₁ u₀ aux₁ *
          (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
           ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod))
        (J_mask idx) := fun idx => by
    -- Collapse the nested 8-sum to `∑ zs : Fin K → Fin J₀ × Fin J` at every `t : ℝ`!
    let edgeVal (e : Fin 4) (t : ℝ) (zs : Fin K → Fin J₀ × Fin J) : ℂ :=
      let u := zs (krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e))
      let w := zs (krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e))
      if he : edgeBool b₁ b₂ b₃ b₄ e = true then
        4 * symBeta sd (ξ + t • v) u w *
          cellDressedTensor hl hJ (ξ + t • v).toSub.val
            (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 0)))
            (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 1)))
            (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 2)))
            (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 3)))
      else symAlpha sd (ξ + t • v) u w
    have hfun_eq : (fun t : ℝ =>
        ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
          cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
          ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) u₃ u₂ aux₃ *
          ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) u₂ u₁ aux₂ *
          ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) u₁ u₀ aux₁ *
          (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
           ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod)) =
        fun t : ℝ => ∑ zs : Fin K → Fin J₀ × Fin J,
          cornerWeight idx zs * (((edgeVal 0 t zs) * (edgeVal 1 t zs)) * ((edgeVal 2 t zs) * (edgeVal 3 t zs))) := by
      funext t
      -- Rewrite nested sum over `fourEdgeWordEquiv`, then collapse to `zs ∘ krewIdx T`:
      let eW := fourEdgeWordEquiv (J₀ := J₀) hJ b₁ b₂ b₃ b₄
      have hpull' : (∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
          cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
          ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) u₀ u₃ aux₄ *
          ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) u₃ u₂ aux₃ *
          ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) u₂ u₁ aux₂ *
          ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) u₁ u₀ aux₁ *
          (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
           ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod)) =
        ∑ xs : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Fin J₀ × Fin J,
          let q := eW.symm xs
          cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) q.1 q.2.1 q.2.2.1 q.2.2.2.1 *
          edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) q.1 q.2.2.2.1 q.2.2.2.2.2.2.2 *
          edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) q.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.1 *
          edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) q.2.2.1 q.2.1 q.2.2.2.2.2.1 *
          edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) q.2.1 q.1 q.2.2.2.2.1 *
          (cumulantProdFlat J₀ m T (fun i => (xs i).1) *
           ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod) := by
        rw [← eW.sum_comp]
        simp_rw [Equiv.symm_apply_apply]; symm
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₀ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u₃ _ => ?_
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        symm; simp_rw [Finset.mul_sum]
        let f (a₁ : EdgeAux b₁ J₀ J) (a₂ : EdgeAux b₂ J₀ J) (a₃ : EdgeAux b₃ J₀ J) (a₄ : EdgeAux b₄ J₀ J) : ℂ :=
          cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
          edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) u₀ u₃ a₄ *
          edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) u₃ u₂ a₃ *
          edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) u₂ u₁ a₂ *
          edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) u₁ u₀ a₁ *
          (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄ i).1) *
           ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ a₁ a₂ a₃ a₄) B).prod)
        have hswap : (∑ a₄, ∑ a₃, ∑ a₂, ∑ a₁, f a₁ a₂ a₃ a₄) = ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄ := by
          let eq4 : (EdgeAux b₄ J₀ J × EdgeAux b₃ J₀ J × EdgeAux b₂ J₀ J × EdgeAux b₁ J₀ J) ≃
              (EdgeAux b₁ J₀ J × EdgeAux b₂ J₀ J × EdgeAux b₃ J₀ J × EdgeAux b₄ J₀ J) :=
            { toFun := fun ⟨a₄, a₃, a₂, a₁⟩ => ⟨a₁, a₂, a₃, a₄⟩
              invFun := fun ⟨a₁, a₂, a₃, a₄⟩ => ⟨a₄, a₃, a₂, a₁⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          trans ∑ q : EdgeAux b₄ J₀ J × EdgeAux b₃ J₀ J × EdgeAux b₂ J₀ J × EdgeAux b₁ J₀ J, f q.2.2.2 q.2.2.1 q.2.1 q.1
          · simp only [Fintype.sum_prod_type]
          · rw [← eq4.symm.sum_comp]; simp only [Fintype.sum_prod_type, eq4, Equiv.coe_fn_symm_mk]
        refine (Finset.sum_congr rfl fun a₄ _ => Finset.sum_congr rfl fun a₃ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => by dsimp only [f]; ring).trans hswap
      rw [hpull']
      -- Now collapse `∑ xs` onto the injective image `zs ↦ zs ∘ krewIdx T`:
      refine Finset.sum_bij_ne_zero (fun xs _ hne => fun c => xs (krewRep T c)) ?_ ?_ ?_ ?_
      · intro xs _ _; exact Finset.mem_univ _
      · intro x₁ _ h1 x₂ _ h2 heq
        have hk1 : ((krewerasBlocks T).map fun B => krewerasBlockWeight p x₁ B).prod ≠ 0 := fun h0 => h1 (by simp [h0])
        have hk2 : ((krewerasBlocks T).map fun B => krewerasBlockWeight p x₂ B).prod ≠ 0 := fun h0 => h2 (by simp [h0])
        calc x₁ = (fun c => x₁ (krewRep T c)) ∘ krewIdx T := eq_comp_krewIdx_of_krewerasWeight_ne_zero hk1
          _ = (fun c => x₂ (krewRep T c)) ∘ krewIdx T := congrArg (· ∘ krewIdx T) heq
          _ = x₂ := (eq_comp_krewIdx_of_krewerasWeight_ne_zero hk2).symm
      · intro zs _ hzs
        refine ⟨zs ∘ krewIdx T, Finset.mem_univ _, ?_, ?_⟩
        · intro h0; apply hzs
          have hwt_eq := krewerasWeight_prod_comp_krewIdx p T zs
          -- `zs ∘ krewIdx T` has the exact same value as `cornerWeight idx zs * ∏ edgeVal`!
          have heq_t : (let q := eW.symm (zs ∘ krewIdx T)
              cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) q.1 q.2.1 q.2.2.1 q.2.2.2.1 *
              edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) q.1 q.2.2.2.1 q.2.2.2.2.2.2.2 *
              edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) q.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.1 *
              edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) q.2.2.1 q.2.1 q.2.2.2.2.2.1 *
              edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) q.2.1 q.1 q.2.2.2.2.1 *
              (cumulantProdFlat J₀ m T (fun i => ((zs ∘ krewIdx T) i).1) *
               ((krewerasBlocks T).map fun B => krewerasBlockWeight p (zs ∘ krewIdx T) B).prod)) =
              cornerWeight idx zs * (edgeVal 0 t zs * edgeVal 1 t zs * (edgeVal 2 t zs * edgeVal 3 t zs)) := by
            rw [hwt_eq]; dsimp only [cornerWeight, edgeVal, eW, fourEdgeWordEquiv, Equiv.coe_fn_symm_mk]
            cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
              (simp only [edgeBool, edgeFactorWeight, edgeStartPos, edgeEndPos, edgeAuxPos,
                corner0, corner1, corner2, corner3, lenB,
                ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, c0, c1, c2, c3, Function.comp_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
                Matrix.head_cons, Matrix.tail_cons]; ring)
          rw [← heq_t]; exact h0
        · funext c; simp [krewIdx_krewRep]
      · intro xs _ hne
        have hk : ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod ≠ 0 := fun h0 => hne (by simp [h0])
        have hxs : xs = (fun c => xs (krewRep T c)) ∘ krewIdx T := eq_comp_krewIdx_of_krewerasWeight_ne_zero hk
        set zs : Fin K → Fin J₀ × Fin J := fun c => xs (krewRep T c)
        have hre : (let q := eW.symm xs
            cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) q.1 q.2.1 q.2.2.1 q.2.2.2.1 *
            edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) q.1 q.2.2.2.1 q.2.2.2.2.2.2.2 *
            edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) q.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.1 *
            edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) q.2.2.1 q.2.1 q.2.2.2.2.2.1 *
            edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) q.2.1 q.1 q.2.2.2.2.1 *
            (cumulantProdFlat J₀ m T (fun i => (xs i).1) *
             ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod)) =
            (let q := eW.symm (zs ∘ krewIdx T)
            cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) q.1 q.2.1 q.2.2.1 q.2.2.2.1 *
            edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) q.1 q.2.2.2.1 q.2.2.2.2.2.2.2 *
            edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) q.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.1 *
            edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) q.2.2.1 q.2.1 q.2.2.2.2.2.1 *
            edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) q.2.1 q.1 q.2.2.2.2.1 *
            (cumulantProdFlat J₀ m T (fun i => ((zs ∘ krewIdx T) i).1) *
             ((krewerasBlocks T).map fun B => krewerasBlockWeight p (zs ∘ krewIdx T) B).prod)) := congrArg
          (fun w : Fin (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → Fin J₀ × Fin J =>
            let q := eW.symm w
            cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) q.1 q.2.1 q.2.2.1 q.2.2.2.1 *
            edgeFactorWeight hl hJ b₄ (if b₄ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₄ then (ξ + t • v).toSub.val else 0) q.1 q.2.2.2.1 q.2.2.2.2.2.2.2 *
            edgeFactorWeight hl hJ b₃ (if b₃ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₃ then (ξ + t • v).toSub.val else 0) q.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.1 *
            edgeFactorWeight hl hJ b₂ (if b₂ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₂ then (ξ + t • v).toSub.val else 0) q.2.2.1 q.2.1 q.2.2.2.2.2.1 *
            edgeFactorWeight hl hJ b₁ (if b₁ then symBeta sd (ξ + t • v) else symAlpha sd (ξ + t • v)) (if b₁ then (ξ + t • v).toSub.val else 0) q.2.1 q.1 q.2.2.2.2.1 *
            (cumulantProdFlat J₀ m T (fun i => (w i).1) *
             ((krewerasBlocks T).map fun B => krewerasBlockWeight p w B).prod)) hxs
        rw [hre, krewerasWeight_prod_comp_krewIdx p T zs]
        dsimp only [cornerWeight, edgeVal, eW, fourEdgeWordEquiv, Equiv.coe_fn_symm_mk]
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
          (simp only [edgeBool, edgeFactorWeight, edgeStartPos, edgeEndPos, edgeAuxPos,
            corner0, corner1, corner2, corner3, lenB,
            ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, c0, c1, c2, c3, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]; ring)
    rw [hfun_eq]
    have hedge_jet : ∀ (zs : Fin K → Fin J₀ × Fin J) (e : Fin 4),
        HasJet2At (fun t => edgeVal e t zs) (edgeMaskedJet e zs) := fun zs e => by
      dsimp only [edgeVal, edgeMaskedJet, edgeUnmaskedJet, edgeDressJet]
      set u := zs (krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e))
      set w := zs (krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e))
      by_cases huw : u = w
      · rw [if_pos huw]
        by_cases he : edgeBool b₁ b₂ b₃ b₄ e = true
        · simp only [he, ↓reduceDIte, ↓reduceIte]
          have h0 : ∀ t : ℝ, symBeta sd (ξ + t • v) u w = 0 := fun t => by
            rw [huw]; unfold symBeta; rw [if_neg (by dsimp only [sd, flatSymData]; tauto)]
          refine (HasJet2At.const (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [h0 t])
        · simp only [he, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
          have h1 : ∀ t : ℝ, symAlpha sd (ξ + t • v) u w = 1 := fun t => by
            rw [huw]; unfold symAlpha; rw [if_neg (by dsimp only [sd, flatSymData]; tauto)]
          refine (HasJet2At.const (1 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [h1 t])
      · rw [if_neg huw]
        have hsym := hjet_sym u w huw
        by_cases he : edgeBool b₁ b₂ b₃ b₄ e = true
        · simp only [he, ↓reduceDIte]
          have hβ4 : HasJet2At (fun t : ℝ => (4 : ℂ) * symBeta sd (ξ + t • v) u w)
              ((hsKJet2Eval lam (edgeSymNat e) ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1,
                  newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
               (hsKJet2Eval lam (edgeSymErr e u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2])) := by
            have h1 := hsym.2.const_mul_complex 4
            have h2 : (((hsKJet2Eval lam betaNat ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1,
                  newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
                (hsKJet2Eval lam (betaErr u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2])).map (4 * ·)) =
                (hsKJet2Eval lam (edgeSymNat e) ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1,
                  newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
                (hsKJet2Eval lam (edgeSymErr e u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]) := by
              ext <;> simp [edgeSymNat, edgeSymErr, he, hsKJet2Eval, hsKJet2Smul, hsKEval_smul, Jet2.map, Jet2.add, mul_add]
            rwa [h2] at h1
          have hdr := (hdress ξ v).2.2 hJ
            (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 0)))
            (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 1)))
            (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 2)))
            (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 3)))
          have harg_dr : ![newCellRep hl hJ (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 0))).2,
              newCellRep hl hJ (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 1))).2,
              newCellRep hl hJ (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 2))).2,
              newCellRep hl hJ (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he 3))).2] =
              (fun j : Fin 4 => newCellRep hl hJ (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))).2) := by
            funext j; fin_cases j <;> rfl
          rw [harg_dr] at hdr
          exact hβ4.mul hdr
        · simp only [he, Bool.false_eq_true, ↓reduceDIte]
          have hmul1 : ∀ z : Jet2 ℂ, z.mul (Jet2.const 1) = z := fun z => by ext <;> simp [Jet2.mul, Jet2.const]
          rw [hmul1]
          have heq : edgeSymNat e = alphaNat ∧ edgeSymErr e u.1 w.1 = alphaErr u.1 w.1 := by
            simp [edgeSymNat, edgeSymErr, he]
          rw [heq.1, heq.2]; exact hsym.1
    exact HasJet2At.finset_sum Finset.univ fun zs _ =>
      (((hedge_jet zs 0).mul (hedge_jet zs 1)).mul ((hedge_jet zs 2).mul (hedge_jet zs 3))).const_mul_complex (cornerWeight idx zs)
  -- Step 2: Bound `hsNorm s (fun idx => (J_mask idx).c2 - (J_unmask idx).c2) ≤ C_diag_v * (h + 1)^{4s+6} * J₀ * J⁻¹`!
  have hdiag_norm : hsNorm s (fun idx => (J_mask idx).c2 - (J_unmask idx).c2) ≤
      C_diag_v * ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹ := by
    -- Pointwise `sumNorm` bound `≤ E_pt` for both `edgeMaskedJet` and `edgeUnmaskedJet`:
    have hE_pt : ∀ (e : Fin 4) (zs : Fin K → Fin J₀ × Fin J),
        (edgeUnmaskedJet e zs).sumNorm ≤ E_pt ∧ (edgeMaskedJet e zs).sumNorm ≤ E_pt := fun e zs => by
      have hEval_le : ∀ {m : ℕ} (F : HsKJet2 m) (hF : IsHsKJet2 s F) (xs : Fin m → ℝ),
          (∀ j, xs j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
          (hsKJet2Eval lam F xs).sumNorm ≤ (Real.sqrt 2 * qHermiteConst lam) ^ m * hsKJet2Norm s F := fun F hF xs hxs => by
        unfold Jet2.sumNorm hsKJet2Eval hsKJet2Norm; dsimp only
        have h0 := (hsK_eval_le hl hs2 hF.1 hxs).2
        have h1 := (hsK_eval_le hl hs2 hF.2.1 hxs).2
        have h2 := (hsK_eval_le hl hs2 hF.2.2 hxs).2
        linarith
      have hDr_le : (edgeDressJet e zs).sumNorm ≤ D_pt := by
        dsimp only [edgeDressJet]; split_ifs with he
        · have h1 := hEval_le (dressedHead4Jet2 hl ξ v) (hdress ξ v).1
              (fun j : Fin 4 => newCellRep hl hJ (zs (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))).2)
              (fun _ => newCellRep_mem hl hJ _)
          have h2 : hsKJet2Norm s (dressedHead4Jet2 hl ξ v) ≤ 2 * C_dress :=
            (hdress ξ v).2.1.trans (by nlinarith [hξ, hv, hCd])
          dsimp only [D_pt, Fz4]
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (Real.sqrt 2 * qHermiteConst lam) ^ 4)
          linarith
        · simp [Jet2.sumNorm, Jet2.const]; dsimp only [D_pt, Fz4]
          linarith [show 0 ≤ (Real.sqrt 2 * qHermiteConst lam) ^ 4 * (2 * C_dress) by positivity]
      have hS_le : ∀ u w : Fin J₀ × Fin J,
          ((hsKJet2Eval lam (edgeSymNat e) ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1,
              newCellRep hl hJ u.2, newCellRep hl hJ w.2]).add
           (hsKJet2Eval lam (edgeSymErr e u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2])).sumNorm ≤ S_pt := fun u w => by
        have hadd : ∀ a b : Jet2 ℂ, (a.add b).sumNorm ≤ a.sumNorm + b.sumNorm := fun a b => by
          unfold Jet2.sumNorm Jet2.add; linarith [norm_add_le a.c0 b.c0, norm_add_le a.c1 b.c1, norm_add_le a.c2 b.c2]
        have h1 := (hEval_le (edgeSymNat e) (hSn_is e).1
          ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1, newCellRep hl hJ u.2, newCellRep hl hJ w.2]
          (fun j => by fin_cases j <;> [exact coarseCentroid_mem hl hJ₀ _; exact coarseCentroid_mem hl hJ₀ _;
            exact newCellRep_mem hl hJ _; exact newCellRep_mem hl hJ _])).trans
          (mul_le_mul_of_nonneg_left (hSn_is e).2 (by positivity))
        have h2 := (hEval_le (edgeSymErr e u.1 w.1) (hSe_is e u.1 w.1).1
          ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]
          (fun j => by fin_cases j <;> exact newCellRep_mem hl hJ _)).trans
          (mul_le_mul_of_nonneg_left ((hSe_is e u.1 w.1).2.trans (by
            calc 4 * C_sym * (1 + B_M0) ^ 4 * ε₂ = (4 * C_sym) * ((1 + B_M0) ^ 4 * ε₂) := by ring
              _ ≤ (4 * C_sym) * δ_sym := mul_le_mul_of_nonneg_left hε_small (by positivity)
              _ = 4 * C_sym * δ_sym := by ring)) (by positivity))
        refine (hadd _ _).trans ?_; dsimp only [S_pt, Fz4, Fz2]
        have : (0 : ℝ) ≤ (Real.sqrt 2 * qHermiteConst lam) ^ 4 * M_sym := by positivity
        linarith
      have hunm : (edgeUnmaskedJet e zs).sumNorm ≤ E_pt :=
        (Jet2.sumNorm_mul_le _ _).trans (mul_le_mul (hS_le _ _) hDr_le (Jet2.sumNorm_nonneg _) (by dsimp only [S_pt, Fz4, Fz2]; positivity))
      refine ⟨hunm, ?_⟩
      dsimp only [edgeMaskedJet]; split_ifs
      · simp [Jet2.sumNorm, Jet2.const]; dsimp only [E_pt, S_pt, D_pt, Fz4, Fz2]; positivity
      · simp [Jet2.sumNorm, Jet2.const]
        have h1 : (1 : ℝ) ≤ S_pt := by dsimp only [S_pt, Fz4, Fz2]; linarith [show 0 ≤ 4 * ((Real.sqrt 2 * qHermiteConst lam) ^ 4 * M_sym + (Real.sqrt 2 * qHermiteConst lam) ^ 2 * C_sym * δ_sym) by positivity]
        have h2 : (1 : ℝ) ≤ D_pt := by dsimp only [D_pt, Fz4]; linarith [show 0 ≤ (Real.sqrt 2 * qHermiteConst lam) ^ 4 * (2 * C_dress) by positivity]
        exact one_le_mul_of_one_le_of_one_le h1 h2
      · exact hunm
    have hcell_pt : ∀ (idx : HeadIdx4 h) (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J),
        ‖cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃‖ ≤
          Fz4 * M_G4 * qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 4 := fun idx u₀ u₁ u₂ u₃ => by
      have hG := (hsK_eval_le hl hs2 hG4_is
        (xs := ![newCellRep hl hJ u₀.2, newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2])
        (fun j : Fin 4 => by fin_cases j <;> exact newCellRep_mem hl hJ _)).2.trans
        (mul_le_mul_of_nonneg_left hG4_le (by positivity))
      have hGeq := hG4_ev ![newCellRep hl hJ u₀.2, newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2]
        (fun j => by fin_cases j <;> exact newCellRep_mem hl hJ _)
      unfold cellDressedTensor profileVal; dsimp only
      rw [Finset.sum_eq_single idx (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Pi.single_eq_same, one_mul, norm_mul, Complex.norm_real]
      have hGe2 : ‖((nativeGKernel lam (newCellRep hl hJ u₀.2) (newCellRep hl hJ u₁.2) *
          nativeGKernel lam (newCellRep hl hJ u₁.2) (newCellRep hl hJ u₂.2) *
          nativeGKernel lam (newCellRep hl hJ u₂.2) (newCellRep hl hJ u₃.2) *
          nativeGKernel lam (newCellRep hl hJ u₃.2) (newCellRep hl hJ u₀.2) : ℝ) : ℂ)‖ ≤ Fz4 * M_G4 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons] at hGeq
        rw [← hGeq]; exact hG
      rw [Complex.norm_real] at hGe2
      have hprod_e : ‖∏ j : Fin 4, ((orthoQHermite lam (idx.val j)
          (![newCellRep hl hJ u₀.2, newCellRep hl hJ u₁.2, newCellRep hl hJ u₂.2, newCellRep hl hJ u₃.2] j) : ℝ) : ℂ)‖ ≤
          qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 4 := by
        rw [norm_prod]
        calc ∏ j : Fin 4, ‖((orthoQHermite lam (idx.val j) _ : ℝ) : ℂ)‖
            ≤ ∏ _j : Fin 4, (qHermiteConst lam * ((h : ℝ) + 1)) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
              rw [Complex.norm_real, Real.norm_eq_abs]
              have hj_le : idx.val j ≤ h := by
                have hsum := mem_headIdx4Finset_iff.mp idx.2
                rw [← Fin.sum_univ_four] at hsum
                exact (Finset.single_le_sum (f := idx.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
              exact (orthoQHermite_abs_le hl (idx.val j) (by fin_cases j <;> exact newCellRep_mem hl hJ _)).trans
                (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hj_le 1) hBq.le)
          _ = qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 4 := by simp [mul_pow]
      rw [orthoBasis4, Complex.ofReal_prod]
      have hFz4_nn : 0 ≤ Fz4 := pow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hBq.le) 4
      exact (mul_le_mul hGe2 hprod_e (norm_nonneg _) (mul_nonneg hFz4_nn hMG4.le)).trans_eq (by ring)
    have hFz4_nn : 0 ≤ Fz4 := pow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hBq.le) 4
    have hEpt_nn : 0 ≤ E_pt := by dsimp only [E_pt, S_pt, D_pt, Fz2]; positivity
    have hzero_off : ∀ zs : Fin K → Fin J₀ × Fin J,
        (∀ e : Fin 4, zs (krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e)) ≠ zs (krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e))) →
        (prod4Jet (fun e => edgeMaskedJet e zs)).c2 - (prod4Jet (fun e => edgeUnmaskedJet e zs)).c2 = 0 := fun zs hall => by
      have heq : (fun e : Fin 4 => edgeMaskedJet e zs) = fun e => edgeUnmaskedJet e zs := funext fun e => by
        dsimp only [edgeMaskedJet]; rw [if_neg (hall e)]
      rw [heq, _root_.sub_self]
    have hpt_diff : ∀ zs : Fin K → Fin J₀ × Fin J,
        ‖(prod4Jet (fun e => edgeMaskedJet e zs)).c2 - (prod4Jet (fun e => edgeUnmaskedJet e zs)).c2‖ ≤ 2 * E_pt ^ 4 := fun zs => by
      have hEpt2_nn : 0 ≤ E_pt * E_pt := mul_nonneg hEpt_nn hEpt_nn
      have h1 : ‖(prod4Jet (fun e => edgeMaskedJet e zs)).c2‖ ≤ E_pt ^ 4 := by
        have hc : ‖(prod4Jet (fun e => edgeMaskedJet e zs)).c2‖ ≤ (prod4Jet (fun e => edgeMaskedJet e zs)).sumNorm := by
          unfold Jet2.sumNorm; linarith [norm_nonneg (prod4Jet (fun e => edgeMaskedJet e zs)).c0,
            norm_nonneg (prod4Jet (fun e => edgeMaskedJet e zs)).c1]
        have hm1 := Jet2.sumNorm_mul_le (edgeMaskedJet 0 zs) (edgeMaskedJet 1 zs)
        have hm2 := Jet2.sumNorm_mul_le (edgeMaskedJet 2 zs) (edgeMaskedJet 3 zs)
        have hm := (Jet2.sumNorm_mul_le _ _).trans (mul_le_mul hm1 hm2
          (Jet2.sumNorm_nonneg (E := ℂ) _) (mul_nonneg (Jet2.sumNorm_nonneg (E := ℂ) _) (Jet2.sumNorm_nonneg (E := ℂ) _)))
        have h4 := mul_le_mul (mul_le_mul (hE_pt 0 zs).2 (hE_pt 1 zs).2 (Jet2.sumNorm_nonneg (E := ℂ) _) hEpt_nn)
          (mul_le_mul (hE_pt 2 zs).2 (hE_pt 3 zs).2 (Jet2.sumNorm_nonneg (E := ℂ) _) hEpt_nn)
          (mul_nonneg (Jet2.sumNorm_nonneg (E := ℂ) _) (Jet2.sumNorm_nonneg (E := ℂ) _)) hEpt2_nn
        exact hc.trans (hm.trans (h4.trans_eq (by ring)))
      have h2 : ‖(prod4Jet (fun e => edgeUnmaskedJet e zs)).c2‖ ≤ E_pt ^ 4 := by
        have hc : ‖(prod4Jet (fun e => edgeUnmaskedJet e zs)).c2‖ ≤ (prod4Jet (fun e => edgeUnmaskedJet e zs)).sumNorm := by
          unfold Jet2.sumNorm; linarith [norm_nonneg (prod4Jet (fun e => edgeUnmaskedJet e zs)).c0,
            norm_nonneg (prod4Jet (fun e => edgeUnmaskedJet e zs)).c1]
        have hm1 := Jet2.sumNorm_mul_le (edgeUnmaskedJet 0 zs) (edgeUnmaskedJet 1 zs)
        have hm2 := Jet2.sumNorm_mul_le (edgeUnmaskedJet 2 zs) (edgeUnmaskedJet 3 zs)
        have hm := (Jet2.sumNorm_mul_le _ _).trans (mul_le_mul hm1 hm2
          (Jet2.sumNorm_nonneg (E := ℂ) _) (mul_nonneg (Jet2.sumNorm_nonneg (E := ℂ) _) (Jet2.sumNorm_nonneg (E := ℂ) _)))
        have h4 := mul_le_mul (mul_le_mul (hE_pt 0 zs).1 (hE_pt 1 zs).1 (Jet2.sumNorm_nonneg (E := ℂ) _) hEpt_nn)
          (mul_le_mul (hE_pt 2 zs).1 (hE_pt 3 zs).1 (Jet2.sumNorm_nonneg (E := ℂ) _) hEpt_nn)
          (mul_nonneg (Jet2.sumNorm_nonneg (E := ℂ) _) (Jet2.sumNorm_nonneg (E := ℂ) _)) hEpt2_nn
        exact hc.trans (hm.trans (h4.trans_eq (by ring)))
      exact (norm_sub_le _ _).trans (by linarith)
    have hentry : ∀ idx : HeadIdx4 h,
        ‖(J_mask idx).c2 - (J_unmask idx).c2‖ ≤ C_diag_v * ((h : ℝ) + 1) ^ 4 * (J₀ : ℝ) * (J : ℝ)⁻¹ := fun idx => by
      dsimp only [J_mask, J_unmask]
      rw [← Finset.sum_sub_distrib]
      have hsub_term : ∀ zs : Fin K → Fin J₀ × Fin J,
          cornerWeight idx zs * (prod4Jet (fun e => edgeMaskedJet e zs)).c2 -
            cornerWeight idx zs * (prod4Jet (fun e => edgeUnmaskedJet e zs)).c2 =
          cornerWeight idx zs * ((prod4Jet (fun e => edgeMaskedJet e zs)).c2 -
            (prod4Jet (fun e => edgeUnmaskedJet e zs)).c2) := fun _ => by ring
      simp_rw [hsub_term]
      have hbd := diag_mask_entry_bound hl hJ₀ hJ (by omega : 1 ≤ K) hτ0 hb
        (fun e => krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e))
        (fun e => krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e))
        (fun e => edgeStartPos_ne_edgeEndPos_krew hD e)
        (fun zs => cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) (zs c0) (zs c1) (zs c2) (zs c3))
        (fun β => cumulantProdFlat J₀ m T (β ∘ krewIdx T))
        (fun zs => (prod4Jet (fun e => edgeMaskedJet e zs)).c2 - (prod4Jet (fun e => edgeUnmaskedJet e zs)).c2)
        (Fz4 * M_G4 * qHermiteConst lam ^ 4 * ((h : ℝ) + 1) ^ 4)
        (2 * E_pt ^ 4) M_krew
        (mul_nonneg (mul_nonneg (mul_nonneg hFz4_nn hMG4.le) (pow_nonneg hBq.le 4)) (by positivity))
        (mul_nonneg (by norm_num) (pow_nonneg hEpt_nn 4))
        (fun zs => hcell_pt idx (zs c0) (zs c1) (zs c2) (zs c3))
        hpt_diff hzero_off (hkrew_bds hJ₀ m hm1 hdisc_le1 hlen12 T).1
      exact hbd.trans_eq (by dsimp only [C_diag_v]; ring)
    have hCdiag_nn : 0 ≤ C_diag_v := by
      dsimp only [C_diag_v]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg hFz4_nn hMG4.le) (pow_nonneg hBq.le 4)))
        (mul_nonneg (by norm_num) (pow_nonneg hEpt_nn 4))) hMkrew.le
    exact (hsNorm_le_of_entry_le _ (mul_nonneg (mul_nonneg (mul_nonneg hCdiag_nn (by positivity)) hJ₀p.le) (inv_nonneg.mpr hJp.le)) hentry).trans_eq (by ring)
  -- Step 3: Build `H_unmask : HsKJet2 4` matching `J_unmask idx` exactly with norm `≤ C_main_v * B_N^4 * B_N0^r + C_err_v * B_M^4 * B_M0^r * (1 + B_M0)^4 * ε₂`!
  -- Coordinate maps in `Fin (2 * r + 8)` (`Main`) and `Fin (r + 4)` (`Err`):
  let xSlotN (c : Fin K) : Fin (2 * r + 8) := ⟨2 * (e4.symm c).val, by have := (e4.symm c).isLt; omega⟩
  let ySlotN (c : Fin K) : Fin (2 * r + 8) := ⟨2 * (e4.symm c).val + 1, by have := (e4.symm c).isLt; omega⟩
  let ySlotM (c : Fin K) : Fin (r + 4) := e4.symm c
  let cumJetK : HsKJet2 K := ⟨cumulantProdFlatHsK hl T, fun _ => 0, fun _ => 0⟩
  have hcumJetK_is : IsHsKJet2 s cumJetK := ⟨hcumHsK_is, hsK_zero s K, hsK_zero s K⟩
  let gJet4 : HsKJet2 4 := ⟨gKernel4HsK hl, fun _ => 0, fun _ => 0⟩
  have hgJet4_is : IsHsKJet2 s gJet4 := ⟨hG4_is, hsK_zero s 4, hsK_zero s 4⟩
  let φG_N : Fin 4 → Fin (2 * r + 8) := ![ySlotN c0, ySlotN c1, ySlotN c2, ySlotN c3]
  let φG_M : Fin 4 → Fin (r + 4) := ![ySlotM c0, ySlotM c1, ySlotM c2, ySlotM c3]
  -- Step 3A: Main term (`c_cent * ∏ edgeSymNat * gKernel4 * ∏ dress`) via `fourCornerN_jet2_bound`!
  let cumJ_N : HsKJet2 (2 * r + 8) := hsKJet2Pullback hl xSlotN cumJetK
  have hcumJ_N : IsHsKJet2 s cumJ_N ∧ hsKJet2Norm s cumJ_N ≤ PK * M_cumT := by
    have hp := hsKJet2_pullback_bound hl hs xSlotN hcumJetK_is
    refine ⟨hp.1, hp.2.trans ?_⟩
    unfold hsKJet2Norm; dsimp only [cumJetK]; rw [hsKNorm_fun_zero s _, add_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hcumHsK_le (by positivity)
  let gJ_N : HsKJet2 (2 * r + 8) := hsKJet2Pullback hl φG_N gJet4
  have hgJ_N : IsHsKJet2 s gJ_N ∧ hsKJet2Norm s gJ_N ≤ P4 * M_G4 := by
    have hp := hsKJet2_pullback_bound hl hs φG_N hgJet4_is
    refine ⟨hp.1, hp.2.trans ?_⟩
    unfold hsKJet2Norm; dsimp only [gJet4]; rw [hsKNorm_fun_zero s _, add_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hG4_le (by positivity)
  let edgeNat_N (e : Fin 4) : HsKJet2 (2 * r + 8) :=
    let cl := krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e)
    let cr := krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e)
    let symP := hsKJet2Pullback hl ![xSlotN cl, xSlotN cr, ySlotN cl, ySlotN cr] (edgeSymNat e)
    let drP := if he : edgeBool b₁ b₂ b₃ b₄ e = true then
        hsKJet2Pullback hl (fun j => ySlotN (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (dressedHead4Jet2 hl ξ v)
      else hsKJet2Const ⟨1, 0, 0⟩
    hsKJet2Mul hl symP drP
  have hedgeNat_N : ∀ e : Fin 4, IsHsKJet2 s (edgeNat_N e) ∧ hsKJet2Norm s (edgeNat_N e) ≤ M_edge_N := fun e => by
    let cl := krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e)
    let cr := krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e)
    have hsp := hsKJet2_pullback_bound hl hs ![xSlotN cl, xSlotN cr, ySlotN cl, ySlotN cr] (hSn_is e).1
    have hsp_bd : hsKJet2Norm s _ ≤ P4 * (4 * M_sym) := hsp.2.trans (mul_le_mul_of_nonneg_left (hSn_is e).2 (by positivity))
    have hdr_is : IsHsKJet2 s (if he : edgeBool b₁ b₂ b₃ b₄ e = true then
        hsKJet2Pullback hl (fun j => ySlotN (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (dressedHead4Jet2 hl ξ v)
        else hsKJet2Const ⟨1, 0, 0⟩) ∧
      hsKJet2Norm s (if he : edgeBool b₁ b₂ b₃ b₄ e = true then
        hsKJet2Pullback hl (fun j => ySlotN (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (dressedHead4Jet2 hl ξ v)
        else hsKJet2Const ⟨1, 0, 0⟩) ≤ D_bd := by
      split_ifs with he
      · have hp := hsKJet2_pullback_bound hl hs (fun j => ySlotN (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (hdress ξ v).1
        refine ⟨hp.1, hp.2.trans ?_⟩
        have h1 : hsKJet2Norm s (dressedHead4Jet2 hl ξ v) ≤ 2 * C_dress := (hdress ξ v).2.1.trans (by nlinarith [hξ, hv, hCd])
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (hs1AlgConst lam s) ^ 4)
        dsimp only [D_bd, P4]; linarith
      · have hc := hsKJet2_const s (2 * r + 8) ⟨1, 0, 0⟩
        refine ⟨hc.1, ?_⟩; rw [hc.2]; simp [Jet2.sumNorm]; dsimp only [D_bd, P4]
        linarith [show 0 ≤ (hs1AlgConst lam s) ^ 4 * (2 * C_dress) by positivity]
    have hm := hsKJet2_mul hl hs hsp.1 hdr_is.1
    refine ⟨hm.1, hm.2.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsp_bd hKN.le) hdr_is.2 (hsKJet2Norm_nonneg s _) (by positivity)
  let prod4_N : HsKJet2 (2 * r + 8) :=
    hsKJet2Mul hl (hsKJet2Mul hl (edgeNat_N 0) (edgeNat_N 1)) (hsKJet2Mul hl (edgeNat_N 2) (edgeNat_N 3))
  let F_main : HsKJet2 (2 * r + 8) := hsKJet2Mul hl (hsKJet2Mul hl cumJ_N gJ_N) prod4_N
  have hF_main : IsHsKJet2 s F_main ∧ hsKJet2Norm s F_main ≤ C_main_v := by
    have h01 := hsKJet2_mul hl hs (hedgeNat_N 0).1 (hedgeNat_N 1).1
    have h23 := hsKJet2_mul hl hs (hedgeNat_N 2).1 (hedgeNat_N 3).1
    have hp4 := hsKJet2_mul hl hs h01.1 h23.1
    have hcg := hsKJet2_mul hl hs hcumJ_N.1 hgJ_N.1
    have hfm := hsKJet2_mul hl hs hcg.1 hp4.1
    refine ⟨hfm.1, ?_⟩
    have h01_b : hsKJet2Norm s _ ≤ K_N * M_edge_N * M_edge_N :=
      h01.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hedgeNat_N 0).2 hKN.le) (hedgeNat_N 1).2 (hsKJet2Norm_nonneg s _) (by positivity))
    have h23_b : hsKJet2Norm s _ ≤ K_N * M_edge_N * M_edge_N :=
      h23.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hedgeNat_N 2).2 hKN.le) (hedgeNat_N 3).2 (hsKJet2Norm_nonneg s _) (by positivity))
    have hp4_b : hsKJet2Norm s prod4_N ≤ K_N ^ 3 * M_edge_N ^ 4 :=
      (hp4.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left h01_b hKN.le) h23_b (hsKJet2Norm_nonneg s _) (by positivity))).trans_eq (by ring)
    have hcg_b : hsKJet2Norm s _ ≤ K_N * (PK * M_cumT) * (P4 * M_G4) :=
      hcg.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hcumJ_N.2 hKN.le) hgJ_N.2 (hsKJet2Norm_nonneg s _) (by positivity))
    exact (hfm.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hcg_b hKN.le) hp4_b (hsKJet2Norm_nonneg s _) (by positivity))).trans_eq (by dsimp only [C_main_v]; ring)
  obtain ⟨H_main, hHmain_is, hHmain_bd, hHmain_ev⟩ := fourCornerN_jet2_bound hl hs hJ₀ hJ hBN0 hBN hopN0 hopN r hF_main.1
  -- Step 3B: Generic `β`-indexed `HsKJet2 (r + 4)` edge factor for `σ : Fin 4 → Bool` (`false` = frozen nat, `true` = err)!
  let gJ_M : HsKJet2 (r + 4) := hsKJet2Pullback hl φG_M gJet4
  have hgJ_M : IsHsKJet2 s gJ_M ∧ hsKJet2Norm s gJ_M ≤ P4 * M_G4 := by
    have hp := hsKJet2_pullback_bound hl hs φG_M hgJet4_is
    refine ⟨hp.1, hp.2.trans ?_⟩
    unfold hsKJet2Norm; dsimp only [gJet4]; rw [hsKNorm_fun_zero s _, add_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hG4_le (by positivity)
  let edgeFac_M (σ : Fin 4 → Bool) (β : Fin (r + 4) → Fin J₀) (e : Fin 4) : HsKJet2 (r + 4) :=
    let cl := krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e)
    let cr := krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e)
    let sym2 : HsKJet2 2 :=
      if σ e then edgeSymErr e (β (ySlotM cl)) (β (ySlotM cr))
      else hsKJet2Freeze (k := 2) lam (edgeSymNat e) ![coarseCentroid hl hJ₀ (β (ySlotM cl)), coarseCentroid hl hJ₀ (β (ySlotM cr))]
    let symP := hsKJet2Pullback hl ![ySlotM cl, ySlotM cr] sym2
    let drP := if he : edgeBool b₁ b₂ b₃ b₄ e = true then
        hsKJet2Pullback hl (fun j => ySlotM (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (dressedHead4Jet2 hl ξ v)
      else hsKJet2Const ⟨1, 0, 0⟩
    hsKJet2Mul hl symP drP
  have hedgeFac_M : ∀ (σ : Fin 4 → Bool) (β : Fin (r + 4) → Fin J₀) (e : Fin 4),
      IsHsKJet2 s (edgeFac_M σ β e) ∧
      hsKJet2Norm s (edgeFac_M σ β e) ≤ (if σ e then M_edge_E * ((1 + B_M0) ^ 4 * ε₂) else M_edge_M) := fun σ β e => by
    let cl := krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e)
    let cr := krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e)
    have hdr_is : IsHsKJet2 s (if he : edgeBool b₁ b₂ b₃ b₄ e = true then
        hsKJet2Pullback hl (fun j => ySlotM (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (dressedHead4Jet2 hl ξ v)
        else hsKJet2Const ⟨1, 0, 0⟩) ∧
      hsKJet2Norm s (if he : edgeBool b₁ b₂ b₃ b₄ e = true then
        hsKJet2Pullback hl (fun j => ySlotM (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (dressedHead4Jet2 hl ξ v)
        else hsKJet2Const ⟨1, 0, 0⟩) ≤ D_bd := by
      split_ifs with he
      · have hp := hsKJet2_pullback_bound hl hs (fun j => ySlotM (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (hdress ξ v).1
        refine ⟨hp.1, hp.2.trans ?_⟩
        have h1 : hsKJet2Norm s (dressedHead4Jet2 hl ξ v) ≤ 2 * C_dress := (hdress ξ v).2.1.trans (by nlinarith [hξ, hv, hCd])
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (hs1AlgConst lam s) ^ 4)
        dsimp only [D_bd, P4]; linarith
      · have hc := hsKJet2_const s (r + 4) ⟨1, 0, 0⟩
        refine ⟨hc.1, ?_⟩; rw [hc.2]; simp [Jet2.sumNorm]; dsimp only [D_bd, P4]
        linarith [show 0 ≤ (hs1AlgConst lam s) ^ 4 * (2 * C_dress) by positivity]
    dsimp only [edgeFac_M]
    by_cases hσ : σ e = true
    · rw [if_pos hσ, if_pos hσ]
      have hsp := hsKJet2_pullback_bound hl hs ![ySlotM cl, ySlotM cr] (hSe_is e (β (ySlotM cl)) (β (ySlotM cr))).1
      have hsp_bd : hsKJet2Norm s _ ≤ P2 * (4 * C_sym * (1 + B_M0) ^ 4 * ε₂) :=
        hsp.2.trans (mul_le_mul_of_nonneg_left (hSe_is e _ _).2 (by positivity))
      have hm := hsKJet2_mul hl hs hsp.1 hdr_is.1
      refine ⟨hm.1, (hm.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsp_bd hKM.le) hdr_is.2
        (hsKJet2Norm_nonneg s _) (by positivity))).trans_eq (by dsimp only [M_edge_E]; ring)⟩
    · rw [if_neg hσ, if_neg hσ]
      have hfz := hsKJet2_freeze_bound (k := 2) hl hs2 (hSn_is e).1
        (zs := ![coarseCentroid hl hJ₀ (β (ySlotM cl)), coarseCentroid hl hJ₀ (β (ySlotM cr))])
        (fun j => by fin_cases j <;> exact coarseCentroid_mem hl hJ₀ _)
      have hsp := hsKJet2_pullback_bound hl hs ![ySlotM cl, ySlotM cr] hfz.1
      have hsp_bd : hsKJet2Norm s _ ≤ P2 * (4 * Fz2 * M_sym) :=
        (hsp.2.trans (mul_le_mul_of_nonneg_left (hfz.2.trans (mul_le_mul_of_nonneg_left (hSn_is e).2 hFz2.le))
          (by positivity))).trans_eq (by ring)
      have hm := hsKJet2_mul hl hs hsp.1 hdr_is.1
      refine ⟨hm.1, hm.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsp_bd hKM.le) hdr_is.2
        (hsKJet2Norm_nonneg s _) (by positivity))⟩
  let F_M (σ : Fin 4 → Bool) (β : Fin (r + 4) → Fin J₀) : HsKJet2 (r + 4) :=
    hsKJet2Mul hl gJ_M
      (hsKJet2Mul hl (hsKJet2Mul hl (edgeFac_M σ β 0) (edgeFac_M σ β 1))
        (hsKJet2Mul hl (edgeFac_M σ β 2) (edgeFac_M σ β 3)))
  have hFM_allFalse : ∀ β : Fin (r + 4) → Fin J₀,
      IsHsKJet2 s (F_M (fun _ => false) β) ∧
      hsKJet2Norm s (F_M (fun _ => false) β) ≤ K_M ^ 4 * (P4 * M_G4) * M_edge_M ^ 4 := fun β => by
    have h01 := hsKJet2_mul hl hs (hedgeFac_M (fun _ => false) β 0).1 (hedgeFac_M (fun _ => false) β 1).1
    have h23 := hsKJet2_mul hl hs (hedgeFac_M (fun _ => false) β 2).1 (hedgeFac_M (fun _ => false) β 3).1
    have hp4 := hsKJet2_mul hl hs h01.1 h23.1
    have hfm := hsKJet2_mul hl hs hgJ_M.1 hp4.1
    have hb0 : hsKJet2Norm s (edgeFac_M (fun _ => false) β 0) ≤ M_edge_M := by
      have h := (hedgeFac_M (fun _ => false) β 0).2; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
    have hb1 : hsKJet2Norm s (edgeFac_M (fun _ => false) β 1) ≤ M_edge_M := by
      have h := (hedgeFac_M (fun _ => false) β 1).2; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
    have hb2 : hsKJet2Norm s (edgeFac_M (fun _ => false) β 2) ≤ M_edge_M := by
      have h := (hedgeFac_M (fun _ => false) β 2).2; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
    have hb3 : hsKJet2Norm s (edgeFac_M (fun _ => false) β 3) ≤ M_edge_M := by
      have h := (hedgeFac_M (fun _ => false) β 3).2; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
    have h01_b : hsKJet2Norm s _ ≤ K_M * M_edge_M * M_edge_M :=
      h01.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb0 hKM.le) hb1 (hsKJet2Norm_nonneg s _) (by positivity))
    have h23_b : hsKJet2Norm s _ ≤ K_M * M_edge_M * M_edge_M :=
      h23.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb2 hKM.le) hb3 (hsKJet2Norm_nonneg s _) (by positivity))
    have hp4_b : hsKJet2Norm s _ ≤ K_M ^ 3 * M_edge_M ^ 4 :=
      (hp4.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left h01_b hKM.le) h23_b (hsKJet2Norm_nonneg s _) (by positivity))).trans_eq (by ring)
    exact ⟨hfm.1, (hfm.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hgJ_M.2 hKM.le) hp4_b
      (hsKJet2Norm_nonneg s _) (by positivity))).trans_eq (by ring)⟩
  have hFM_someTrue : ∀ (σ : Fin 4 → Bool), (∃ e, σ e = true) → ∀ β : Fin (r + 4) → Fin J₀,
      IsHsKJet2 s (F_M σ β) ∧
      hsKJet2Norm s (F_M σ β) ≤ K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E * ((1 + B_M0) ^ 4 * ε₂) := fun σ hσ β => by
    have h01 := hsKJet2_mul hl hs (hedgeFac_M σ β 0).1 (hedgeFac_M σ β 1).1
    have h23 := hsKJet2_mul hl hs (hedgeFac_M σ β 2).1 (hedgeFac_M σ β 3).1
    have hp4 := hsKJet2_mul hl hs h01.1 h23.1
    have hfm := hsKJet2_mul hl hs hgJ_M.1 hp4.1
    have hle_max : ∀ e : Fin 4, hsKJet2Norm s (edgeFac_M σ β e) ≤ M_edge_max := fun e => by
      have h1 := (hedgeFac_M σ β e).2
      split_ifs at h1 with he
      · exact h1.trans ((mul_le_mul_of_nonneg_left hε_small hMeE.le).trans (le_max_right _ _))
      · exact h1.trans (le_max_left _ _)
    have hmul4 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ,
        0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 →
        a0 ≤ b0 → a1 ≤ b1 → a2 ≤ b2 → a3 ≤ b3 →
        a0 * a1 * a2 * a3 ≤ b0 * b1 * b2 * b3 := fun a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 h0 h1 h2 h3 =>
      mul_le_mul
        (mul_le_mul (mul_le_mul h0 h1 ha1 (ha0.trans h0)) h2 ha2 (mul_nonneg (ha0.trans h0) (ha1.trans h1)))
        h3 ha3 (mul_nonneg (mul_nonneg (ha0.trans h0) (ha1.trans h1)) (ha2.trans h2))
    have hprod_le : hsKJet2Norm s (edgeFac_M σ β 0) * hsKJet2Norm s (edgeFac_M σ β 1) *
        hsKJet2Norm s (edgeFac_M σ β 2) * hsKJet2Norm s (edgeFac_M σ β 3) ≤
        M_edge_max ^ 3 * (M_edge_E * ((1 + B_M0) ^ 4 * ε₂)) := by
      obtain ⟨e, he⟩ := hσ
      have hbe : hsKJet2Norm s (edgeFac_M σ β e) ≤ M_edge_E * ((1 + B_M0) ^ 4 * ε₂) := by
        have h := (hedgeFac_M σ β e).2; rw [if_pos he] at h; exact h
      have hnn0 := hsKJet2Norm_nonneg s (edgeFac_M σ β 0); have hnn1 := hsKJet2Norm_nonneg s (edgeFac_M σ β 1)
      have hnn2 := hsKJet2Norm_nonneg s (edgeFac_M σ β 2); have hnn3 := hsKJet2Norm_nonneg s (edgeFac_M σ β 3)
      fin_cases e
      · exact (hmul4 _ _ _ _ _ _ _ _ hnn0 hnn1 hnn2 hnn3 hbe (hle_max 1) (hle_max 2) (hle_max 3)).trans_eq (by ring)
      · exact (hmul4 _ _ _ _ _ _ _ _ hnn0 hnn1 hnn2 hnn3 (hle_max 0) hbe (hle_max 2) (hle_max 3)).trans_eq (by ring)
      · exact (hmul4 _ _ _ _ _ _ _ _ hnn0 hnn1 hnn2 hnn3 (hle_max 0) (hle_max 1) hbe (hle_max 3)).trans_eq (by ring)
      · exact (hmul4 _ _ _ _ _ _ _ _ hnn0 hnn1 hnn2 hnn3 (hle_max 0) (hle_max 1) (hle_max 2) hbe).trans_eq (by ring)
    have hp4_b : hsKJet2Norm s (hsKJet2Mul hl (hsKJet2Mul hl (edgeFac_M σ β 0) (edgeFac_M σ β 1))
        (hsKJet2Mul hl (edgeFac_M σ β 2) (edgeFac_M σ β 3))) ≤
        K_M ^ 3 * (M_edge_max ^ 3 * (M_edge_E * ((1 + B_M0) ^ 4 * ε₂))) := by
      have h1 := hp4.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left h01.2 hKM.le) h23.2 (hsKJet2Norm_nonneg s _)
        (mul_nonneg hKM.le (mul_nonneg (mul_nonneg hKM.le (hsKJet2Norm_nonneg s _)) (hsKJet2Norm_nonneg s _))))
      refine h1.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hKM.le 3)))
    exact ⟨hfm.1, (hfm.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hgJ_M.2 hKM.le) hp4_b
      (hsKJet2Norm_nonneg s _) (by positivity))).trans_eq (by ring)⟩
  -- Step 3C: Contract `F_M` via `fourCornerM_jet2_bound` and sum over `β`!
  have hM_all : ∀ (σ : Fin 4 → Bool) (β : Fin (r + 4) → Fin J₀),
      ∃ H4 : HsKJet2 4, IsHsKJet2 s H4 ∧ hsKJet2Norm s H4 ≤ B_M ^ 4 * B_M0 ^ r * hsKJet2Norm s (F_M σ β) ∧
        ∀ idx : HeadIdx4 h,
          (⟨H4.c0 idx.val, H4.c1 idx.val, H4.c2 idx.val⟩ : Jet2 ℂ) =
            let term (as : Fin (r + 4) → Fin J) : Jet2 ℂ :=
              (hsKJet2Eval lam (F_M σ β) (fun q => newCellRep hl hJ (as q))).map
                (((∏ q : Fin (r + 4), (((J₀ : ℝ) * p (β q, as q) : ℝ) : ℂ)) *
                  ((orthoQHermite lam (idx.val 0) (newCellRep hl hJ (as ⟨r, by omega⟩)) : ℝ) : ℂ) *
                  ((orthoQHermite lam (idx.val 1) (newCellRep hl hJ (as ⟨r + 1, by omega⟩)) : ℝ) : ℂ) *
                  ((orthoQHermite lam (idx.val 2) (newCellRep hl hJ (as ⟨r + 2, by omega⟩)) : ℝ) : ℂ) *
                  ((orthoQHermite lam (idx.val 3) (newCellRep hl hJ (as ⟨r + 3, by omega⟩)) : ℝ) : ℂ)) * ·)
            ⟨∑ as, (term as).c0, ∑ as, (term as).c1, ∑ as, (term as).c2⟩ := fun σ β =>
    fourCornerM_jet2_bound hl hs hJ₀ hJ hBM0 hBM hopM0 hopM r β
      (by by_cases hσ : ∃ e, σ e = true
          · exact (hFM_someTrue σ hσ β).1
          · have heq : σ = fun _ => false := funext fun e => by
              cases h : σ e; rfl; exact (hσ ⟨e, h⟩).elim
            rw [heq]; exact (hFM_allFalse β).1)
  choose HM hHM_is hHM_bd hHM_ev using hM_all
  -- Build `H_err_cum` (`σ = false⁴`, weighted by `J₀^{-K} * (cum_m - cum_cent)`) and `H_err_sym` (`σ ≠ false⁴`, weighted by `J₀^{-K} * cum_m`):
  let wCumDiff (β : Fin (r + 4) → Fin J₀) : ℂ :=
    (((J₀ : ℝ)⁻¹ ^ K : ℝ) : ℂ) *
      (cumulantProdFlat J₀ m T (fun i => β (e4.symm (krewIdx T i))) -
       cumulantProdFlatCent hl hJ₀ T (fun i => β (e4.symm (krewIdx T i))))
  let wCumFull (β : Fin (r + 4) → Fin J₀) : ℂ :=
    (((J₀ : ℝ)⁻¹ ^ K : ℝ) : ℂ) * cumulantProdFlat J₀ m T (fun i => β (e4.symm (krewIdx T i)))
  let H_err_cum : HsKJet2 4 :=
    ⟨fun n => ∑ β, (hsKJet2Smul (wCumDiff β) (HM (fun _ => false) β)).c0 n,
     fun n => ∑ β, (hsKJet2Smul (wCumDiff β) (HM (fun _ => false) β)).c1 n,
     fun n => ∑ β, (hsKJet2Smul (wCumDiff β) (HM (fun _ => false) β)).c2 n⟩
  let H_err_sym_one (σ : Fin 4 → Bool) : HsKJet2 4 :=
    ⟨fun n => ∑ β, (hsKJet2Smul (wCumFull β) (HM σ β)).c0 n,
     fun n => ∑ β, (hsKJet2Smul (wCumFull β) (HM σ β)).c1 n,
     fun n => ∑ β, (hsKJet2Smul (wCumFull β) (HM σ β)).c2 n⟩
  let S_ne : Finset (Fin 4 → Bool) := Finset.univ.filter (fun σ : Fin 4 → Bool => ∃ e, σ e = true)
  let H_err_sym : HsKJet2 4 :=
    ⟨fun n => ∑ σ ∈ S_ne, (H_err_sym_one σ).c0 n,
     fun n => ∑ σ ∈ S_ne, (H_err_sym_one σ).c1 n,
     fun n => ∑ σ ∈ S_ne, (H_err_sym_one σ).c2 n⟩
  let H_unmask : HsKJet2 4 := (H_main.add H_err_cum).add H_err_sym
  -- Norm bounds on `H_err_cum` and `H_err_sym`:
  have hHec_is_bd : IsHsKJet2 s H_err_cum ∧
      hsKJet2Norm s H_err_cum ≤ C_err_cum * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂ := by
    have hsum := hsKJet2_finset_sum Finset.univ s (fun β => hsKJet2Smul (wCumDiff β) (HM (fun _ => false) β))
      (fun β _ => (hsKJet2_smul s _ (hHM_is _ β)).1)
    refine ⟨hsum.1, hsum.2.trans ?_⟩
    have hdiff_bd := (hkrew_bds hJ₀ m hm1 hdisc_le1 hlen12 T).2.1
    let eβ : (Fin (r + 4) → Fin J₀) ≃ (Fin K → Fin J₀) := Equiv.arrowCongr e4 (Equiv.refl (Fin J₀))
    have hsum_w : (∑ β : Fin (r + 4) → Fin J₀, ‖wCumDiff β‖) ≤ C_krew * ε₂ := by
      have h1 : (∑ β : Fin (r + 4) → Fin J₀, ‖wCumDiff β‖) =
          ((J₀ : ℝ)⁻¹ ^ K) * ∑ β' : Fin K → Fin J₀,
            ‖cumulantProdFlat J₀ m T (β' ∘ krewIdx T) - cumulantProdFlatCent hl hJ₀ T (β' ∘ krewIdx T)‖ := by
        rw [← eβ.sum_comp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only [wCumDiff]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; rfl
      rw [h1]
      refine hdiff_bd.trans (mul_le_mul_of_nonneg_left ?_ hCkrew.le)
      have hinv1 : (J₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ₀_ge1
      have h1' : (J₀ : ℝ)⁻¹ * coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤
          coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) :=
        mul_le_of_le_one_left (coarseArrayDiscrepancy_nonneg _ _ _) hinv1
      have h2' : (coarseMeshDiam hl hJ₀) ^ 2 ≤ (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hJ₀_ge1
      dsimp only [ε₂]; linarith
    have h1BM : (1 : ℝ) ≤ (1 + B_M0) ^ 4 := one_le_pow₀ (by linarith)
    calc ∑ β : Fin (r + 4) → Fin J₀, hsKJet2Norm s (hsKJet2Smul (wCumDiff β) (HM (fun _ => false) β))
        ≤ ∑ β, ‖wCumDiff β‖ * (B_M ^ 4 * B_M0 ^ r * (K_M ^ 4 * (P4 * M_G4) * M_edge_M ^ 4)) :=
          Finset.sum_le_sum fun β _ => by
            rw [(hsKJet2_smul s _ (hHM_is _ β)).2]
            exact mul_le_mul_of_nonneg_left ((hHM_bd _ β).trans (mul_le_mul_of_nonneg_left (hFM_allFalse β).2 (by positivity))) (norm_nonneg _)
      _ = (∑ β, ‖wCumDiff β‖) * (B_M ^ 4 * B_M0 ^ r * (K_M ^ 4 * (P4 * M_G4) * M_edge_M ^ 4)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (C_krew * ε₂) * (B_M ^ 4 * B_M0 ^ r * (K_M ^ 4 * (P4 * M_G4) * M_edge_M ^ 4)) :=
          mul_le_mul_of_nonneg_right hsum_w (by positivity)
      _ = (C_err_cum * B_M ^ 4 * B_M0 ^ r * ε₂) * 1 := by dsimp only [C_err_cum]; ring
      _ ≤ (C_err_cum * B_M ^ 4 * B_M0 ^ r * ε₂) * (1 + B_M0) ^ 4 := mul_le_mul_of_nonneg_left h1BM (by positivity)
      _ = C_err_cum * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂ := by ring
  have hHes_is_bd : IsHsKJet2 s H_err_sym ∧
      hsKJet2Norm s H_err_sym ≤ C_err_sym * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂ := by
    let eβ : (Fin (r + 4) → Fin J₀) ≃ (Fin K → Fin J₀) := Equiv.arrowCongr e4 (Equiv.refl (Fin J₀))
    have hsum_w : (∑ β : Fin (r + 4) → Fin J₀, ‖wCumFull β‖) ≤ M_krew := by
      have h1 : (∑ β : Fin (r + 4) → Fin J₀, ‖wCumFull β‖) =
          ((J₀ : ℝ)⁻¹ ^ K) * ∑ β' : Fin K → Fin J₀, ‖cumulantProdFlat J₀ m T (β' ∘ krewIdx T)‖ := by
        rw [← eβ.sum_comp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only [wCumFull]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; rfl
      rw [h1]; exact (hkrew_bds hJ₀ m hm1 hdisc_le1 hlen12 T).1
    have hone : ∀ σ ∈ S_ne, IsHsKJet2 s (H_err_sym_one σ) ∧
        hsKJet2Norm s (H_err_sym_one σ) ≤
          (K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E) * M_krew * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂ := fun σ hσ => by
      have hσt : ∃ e, σ e = true := (Finset.mem_filter.mp hσ).2
      have hsum := hsKJet2_finset_sum Finset.univ s (fun β => hsKJet2Smul (wCumFull β) (HM σ β))
        (fun β _ => (hsKJet2_smul s _ (hHM_is σ β)).1)
      refine ⟨hsum.1, hsum.2.trans ?_⟩
      calc ∑ β, hsKJet2Norm s (hsKJet2Smul (wCumFull β) (HM σ β))
          ≤ ∑ β, ‖wCumFull β‖ * (B_M ^ 4 * B_M0 ^ r * (K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E * ((1 + B_M0) ^ 4 * ε₂))) :=
            Finset.sum_le_sum fun β _ => by
              rw [(hsKJet2_smul s _ (hHM_is σ β)).2]
              exact mul_le_mul_of_nonneg_left ((hHM_bd σ β).trans (mul_le_mul_of_nonneg_left (hFM_someTrue σ hσt β).2 (by positivity))) (norm_nonneg _)
        _ = (∑ β, ‖wCumFull β‖) * (B_M ^ 4 * B_M0 ^ r * (K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E * ((1 + B_M0) ^ 4 * ε₂))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ M_krew * (B_M ^ 4 * B_M0 ^ r * (K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E * ((1 + B_M0) ^ 4 * ε₂))) :=
            mul_le_mul_of_nonneg_right hsum_w (by positivity)
        _ = _ := by ring
    have hsumS := hsKJet2_finset_sum S_ne s H_err_sym_one fun σ hσ => (hone σ hσ).1
    refine ⟨hsumS.1, hsumS.2.trans ?_⟩
    have hcard_le : (S_ne.card : ℝ) ≤ 16 := by
      have : S_ne.card ≤ Fintype.card (Fin 4 → Bool) := Finset.card_le_univ S_ne
      have h16 : Fintype.card (Fin 4 → Bool) = 16 := by simp
      exact_mod_cast this.trans_eq h16
    calc ∑ σ ∈ S_ne, hsKJet2Norm s (H_err_sym_one σ)
        ≤ ∑ _σ ∈ S_ne, ((K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E) * M_krew * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂) :=
          Finset.sum_le_sum fun σ hσ => (hone σ hσ).2
      _ = (S_ne.card : ℝ) * ((K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E) * M_krew * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 16 * ((K_M ^ 4 * (P4 * M_G4) * M_edge_max ^ 3 * M_edge_E) * M_krew * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_err_sym * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂ := by dsimp only [C_err_sym]; ring
  have hHunmask_is_bd : IsHsKJet2 s H_unmask ∧
      hsKJet2Norm s H_unmask ≤ C_main_v * B_N ^ 4 * B_N0 ^ r + C_err_v * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂ := by
    have ha1 := hsKJet2_add s hHmain_is hHec_is_bd.1
    have ha2 := hsKJet2_add s ha1.1 hHes_is_bd.1
    have hmb : hsKJet2Norm s H_main ≤ C_main_v * B_N ^ 4 * B_N0 ^ r :=
      (hHmain_bd.trans (mul_le_mul_of_nonneg_left hF_main.2 (by positivity))).trans_eq (by ring)
    refine ⟨ha2.1, ?_⟩; dsimp only [C_err_v]; linarith [ha1.2, ha2.2, hHec_is_bd.2, hHes_is_bd.2]
  -- Step 3D: Verify `H_unmask.c2 idx.val = (J_unmask idx).c2` for every `idx : HeadIdx4 h`!
  have hHunmask_eq : ∀ idx : HeadIdx4 h, H_unmask.c2 idx.val = (J_unmask idx).c2 := fun idx => by
    -- Evaluate `F_main` and `F_M σ β` cleanly using `hsKJet2Eval_mul`, `hsKJet2Eval_pullback`, `hsKJet2Eval_freeze`!
    let eUS : (Fin (r + 4) → Fin J₀ × Fin J) ≃ (Fin K → Fin J₀ × Fin J) := Equiv.arrowCongr e4 (Equiv.refl _)
    let eBA : (Fin (r + 4) → Fin J₀) × (Fin (r + 4) → Fin J) ≃ (Fin (r + 4) → Fin J₀ × Fin J) :=
      { toFun := fun ⟨β, as⟩ q => (β q, as q)
        invFun := fun us => (fun q => (us q).1, fun q => (us q).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    let argN (us : Fin (r + 4) → Fin J₀ × Fin J) : Fin (2 * r + 8) → ℝ := fun j =>
      if j.val % 2 = 0 then coarseCentroid hl hJ₀ (us ⟨j.val / 2, by omega⟩).1
      else newCellRep hl hJ (us ⟨j.val / 2, by omega⟩).2
    have hargN_mem : ∀ us j, argN us j ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun us j => by
      dsimp only [argN]; split_ifs; exact coarseCentroid_mem hl hJ₀ _; exact newCellRep_mem hl hJ _
    have hargN_x : ∀ us c, argN us (xSlotN c) = coarseCentroid hl hJ₀ (eUS us c).1 := fun us c => by
      dsimp only [argN, xSlotN, eUS, Equiv.arrowCongr]; simp; rfl
    have hargN_y : ∀ us c, argN us (ySlotN c) = newCellRep hl hJ (eUS us c).2 := fun us c => by
      dsimp only [argN, ySlotN, eUS, Equiv.arrowCongr]; simp [Nat.add_div]; rfl
    -- Helper: jet of single edge `σ e` evaluated at `us`!
    let edgeJet_σ (σ : Fin 4 → Bool) (e : Fin 4) (zs : Fin K → Fin J₀ × Fin J) : Jet2 ℂ :=
      let u := zs (krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e))
      let w := zs (krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e))
      (if σ e then hsKJet2Eval lam (edgeSymErr e u.1 w.1) ![newCellRep hl hJ u.2, newCellRep hl hJ w.2]
       else hsKJet2Eval lam (edgeSymNat e) ![coarseCentroid hl hJ₀ u.1, coarseCentroid hl hJ₀ w.1,
         newCellRep hl hJ u.2, newCellRep hl hJ w.2]).mul (edgeDressJet e zs)
    have hG4_corner : ∀ zs : Fin K → Fin J₀ × Fin J,
        hsKEval lam (gKernel4HsK hl) ![newCellRep hl hJ (zs c0).2, newCellRep hl hJ (zs c1).2,
          newCellRep hl hJ (zs c2).2, newCellRep hl hJ (zs c3).2] *
        (((orthoQHermite lam (idx.val 0) (newCellRep hl hJ (zs c0).2) : ℝ) : ℂ) *
         ((orthoQHermite lam (idx.val 1) (newCellRep hl hJ (zs c1).2) : ℝ) : ℂ) *
         ((orthoQHermite lam (idx.val 2) (newCellRep hl hJ (zs c2).2) : ℝ) : ℂ) *
         ((orthoQHermite lam (idx.val 3) (newCellRep hl hJ (zs c3).2) : ℝ) : ℂ)) =
        cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) (zs c0) (zs c1) (zs c2) (zs c3) := fun zs => by
      rw [hG4_ev _ (fun j => by fin_cases j <;> exact newCellRep_mem hl hJ _)]
      unfold cellDressedTensor profileVal; dsimp only
      rw [Finset.sum_eq_single idx (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Pi.single_eq_same, one_mul]
      unfold orthoBasis4; rw [Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul]
    have hFmain_ev : ∀ us : Fin (r + 4) → Fin J₀ × Fin J,
        hsKJet2Eval lam F_main (argN us) =
        (prod4Jet (fun e => edgeJet_σ (fun _ => false) e (eUS us))).map
          ((cumulantProdFlatCent hl hJ₀ T (fun i => (eUS us (krewIdx T i)).1) *
            hsKEval lam (gKernel4HsK hl) ![newCellRep hl hJ (eUS us c0).2, newCellRep hl hJ (eUS us c1).2,
              newCellRep hl hJ (eUS us c2).2, newCellRep hl hJ (eUS us c3).2]) * ·) := fun us => by
      have h01 := hsKJet2_mul hl hs (hedgeNat_N 0).1 (hedgeNat_N 1).1
      have h23 := hsKJet2_mul hl hs (hedgeNat_N 2).1 (hedgeNat_N 3).1
      have hp4 := hsKJet2_mul hl hs h01.1 h23.1
      have hcg := hsKJet2_mul hl hs hcumJ_N.1 hgJ_N.1
      dsimp only [F_main, prod4_N]
      rw [hsKJet2Eval_mul hl hs hcg.1 hp4.1 (hargN_mem us),
        hsKJet2Eval_mul hl hs hcumJ_N.1 hgJ_N.1 (hargN_mem us),
        hsKJet2Eval_mul hl hs h01.1 h23.1 (hargN_mem us),
        hsKJet2Eval_mul hl hs (hedgeNat_N 0).1 (hedgeNat_N 1).1 (hargN_mem us),
        hsKJet2Eval_mul hl hs (hedgeNat_N 2).1 (hedgeNat_N 3).1 (hargN_mem us)]
      have hcum_e : hsKJet2Eval lam cumJ_N (argN us) =
          Jet2.const (cumulantProdFlatCent hl hJ₀ T (fun i => (eUS us (krewIdx T i)).1)) := by
        rw [hsKJet2Eval_pullback hl hs xSlotN hcumJetK_is (hargN_mem us)]
        ext
        · dsimp only [hsKJet2Eval, Jet2.const, cumJetK]
          have hcomp : (fun i => argN us (xSlotN i)) = fun c => coarseCentroid hl hJ₀ (eUS us c).1 := funext (hargN_x us)
          rw [hcomp]
          exact hcumHsK_ev hJ₀ (fun c => (eUS us c).1)
        · simp [hsKJet2Eval, Jet2.const, cumJetK, hsKEval_fun_zero]
        · simp [hsKJet2Eval, Jet2.const, cumJetK, hsKEval_fun_zero]
      have hg_e : hsKJet2Eval lam gJ_N (argN us) =
          Jet2.const (hsKEval lam (gKernel4HsK hl) ![newCellRep hl hJ (eUS us c0).2, newCellRep hl hJ (eUS us c1).2,
            newCellRep hl hJ (eUS us c2).2, newCellRep hl hJ (eUS us c3).2]) := by
        rw [hsKJet2Eval_pullback hl hs φG_N hgJet4_is (hargN_mem us)]
        ext
        · dsimp only [hsKJet2Eval, Jet2.const, gJet4]; congr 1; funext j; fin_cases j <;> exact hargN_y us _
        · simp [hsKJet2Eval, Jet2.const, gJet4, hsKEval_fun_zero]
        · simp [hsKJet2Eval, Jet2.const, gJet4, hsKEval_fun_zero]
      have he_e : ∀ e : Fin 4, hsKJet2Eval lam (edgeNat_N e) (argN us) = edgeJet_σ (fun _ => false) e (eUS us) := fun e => by
        let cl := krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e)
        let cr := krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e)
        have hsp := hsKJet2_pullback_bound hl hs ![xSlotN cl, xSlotN cr, ySlotN cl, ySlotN cr] (hSn_is e).1
        have hdr_is : IsHsKJet2 s (if he : edgeBool b₁ b₂ b₃ b₄ e = true then
            hsKJet2Pullback hl (fun j => ySlotN (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (dressedHead4Jet2 hl ξ v)
            else hsKJet2Const ⟨1, 0, 0⟩) := by
          split_ifs with he
          · exact (hsKJet2_pullback_bound hl hs _ (hdress ξ v).1).1
          · exact (hsKJet2_const s _ _).1
        dsimp only [edgeNat_N, edgeJet_σ, edgeDressJet]
        rw [hsKJet2Eval_mul hl hs hsp.1 hdr_is (hargN_mem us),
          hsKJet2Eval_pullback hl hs ![xSlotN cl, xSlotN cr, ySlotN cl, ySlotN cr] (hSn_is e).1 (hargN_mem us)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        · congr 1; funext j; fin_cases j <;> first | exact hargN_x us _ | exact hargN_y us _
        · split_ifs with he
          · rw [hsKJet2Eval_pullback hl hs _ (hdress ξ v).1 (hargN_mem us)]
            congr 1; funext j; exact hargN_y us _
          · exact hsKJet2Eval_const lam ⟨1, 0, 0⟩ _
      rw [hcum_e, hg_e, he_e 0, he_e 1, he_e 2, he_e 3]
      ext <;> simp [prod4Jet, Jet2.mul, Jet2.const, Jet2.map] <;> ring
    have hFM_ev : ∀ (σ : Fin 4 → Bool) (β : Fin (r + 4) → Fin J₀) (as : Fin (r + 4) → Fin J),
        hsKJet2Eval lam (F_M σ β) (fun q => newCellRep hl hJ (as q)) =
        (prod4Jet (fun e => edgeJet_σ σ e (eUS (eBA (β, as))))).map
          (hsKEval lam (gKernel4HsK hl) ![newCellRep hl hJ (eUS (eBA (β, as)) c0).2,
            newCellRep hl hJ (eUS (eBA (β, as)) c1).2, newCellRep hl hJ (eUS (eBA (β, as)) c2).2,
            newCellRep hl hJ (eUS (eBA (β, as)) c3).2] * ·) := fun σ β as => by
      have hy_mem : ∀ q : Fin (r + 4), newCellRep hl hJ (as q) ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
        fun q => newCellRep_mem hl hJ (as q)
      have h01 := hsKJet2_mul hl hs (hedgeFac_M σ β 0).1 (hedgeFac_M σ β 1).1
      have h23 := hsKJet2_mul hl hs (hedgeFac_M σ β 2).1 (hedgeFac_M σ β 3).1
      have hp4 := hsKJet2_mul hl hs h01.1 h23.1
      dsimp only [F_M]
      rw [hsKJet2Eval_mul hl hs hgJ_M.1 hp4.1 hy_mem,
        hsKJet2Eval_mul hl hs h01.1 h23.1 hy_mem,
        hsKJet2Eval_mul hl hs (hedgeFac_M σ β 0).1 (hedgeFac_M σ β 1).1 hy_mem,
        hsKJet2Eval_mul hl hs (hedgeFac_M σ β 2).1 (hedgeFac_M σ β 3).1 hy_mem]
      have hg_e : hsKJet2Eval lam gJ_M (fun q => newCellRep hl hJ (as q)) =
          Jet2.const (hsKEval lam (gKernel4HsK hl) ![newCellRep hl hJ (eUS (eBA (β, as)) c0).2,
            newCellRep hl hJ (eUS (eBA (β, as)) c1).2, newCellRep hl hJ (eUS (eBA (β, as)) c2).2,
            newCellRep hl hJ (eUS (eBA (β, as)) c3).2]) := by
        rw [hsKJet2Eval_pullback hl hs φG_M hgJet4_is hy_mem]
        ext
        · dsimp only [hsKJet2Eval, Jet2.const, gJet4]; congr 1; funext j; fin_cases j <;> rfl
        · simp [hsKJet2Eval, Jet2.const, gJet4, hsKEval_fun_zero]
        · simp [hsKJet2Eval, Jet2.const, gJet4, hsKEval_fun_zero]
      have he_e : ∀ e : Fin 4, hsKJet2Eval lam (edgeFac_M σ β e) (fun q => newCellRep hl hJ (as q)) =
          edgeJet_σ σ e (eUS (eBA (β, as))) := fun e => by
        let cl := krewIdx T (edgeStartPos b₁ b₂ b₃ b₄ e)
        let cr := krewIdx T (edgeEndPos b₁ b₂ b₃ b₄ e)
        have hsym2_is : IsHsKJet2 s (if σ e then edgeSymErr e (β (ySlotM cl)) (β (ySlotM cr))
            else hsKJet2Freeze (k := 2) lam (edgeSymNat e) ![coarseCentroid hl hJ₀ (β (ySlotM cl)), coarseCentroid hl hJ₀ (β (ySlotM cr))]) := by
          split_ifs
          · exact (hSe_is e _ _).1
          · exact (hsKJet2_freeze_bound (k := 2) hl hs2 (hSn_is e).1 (fun j => by fin_cases j <;> exact coarseCentroid_mem hl hJ₀ _)).1
        have hsp := hsKJet2_pullback_bound hl hs ![ySlotM cl, ySlotM cr] hsym2_is
        have hdr_is : IsHsKJet2 s (if he : edgeBool b₁ b₂ b₃ b₄ e = true then
            hsKJet2Pullback hl (fun j => ySlotM (krewIdx T (edgeAuxPos b₁ b₂ b₃ b₄ e he j))) (dressedHead4Jet2 hl ξ v)
            else hsKJet2Const ⟨1, 0, 0⟩) := by
          split_ifs with he
          · exact (hsKJet2_pullback_bound hl hs _ (hdress ξ v).1).1
          · exact (hsKJet2_const s _ _).1
        dsimp only [edgeFac_M, edgeJet_σ, edgeDressJet]
        rw [hsKJet2Eval_mul hl hs hsp.1 hdr_is hy_mem,
          hsKJet2Eval_pullback hl hs ![ySlotM cl, ySlotM cr] hsym2_is hy_mem]
        congr 1
        · by_cases hσe : σ e = true
          · rw [if_pos hσe, if_pos hσe]; congr 1
            funext j; fin_cases j <;> rfl
          · rw [if_neg hσe, if_neg hσe]
            rw [hsKJet2Eval_freeze (k := 2) hl hs2 (hSn_is e).1
              (fun j => by fin_cases j <;> exact coarseCentroid_mem hl hJ₀ _)
              (fun j => by fin_cases j <;> exact newCellRep_mem hl hJ _)]
            congr 1; funext j; fin_cases j <;> rfl
        · split_ifs with he
          · rw [hsKJet2Eval_pullback hl hs _ (hdress ξ v).1 hy_mem]; congr 1
          · exact hsKJet2Eval_const lam ⟨1, 0, 0⟩ _
      rw [hg_e, he_e 0, he_e 1, he_e 2, he_e 3]
      ext <;> simp [prod4Jet, Jet2.mul, Jet2.const, Jet2.map] <;> ring
    -- Combine `H_main + H_err_cum + H_err_sym` over `zs : Fin K → Fin J₀ × Fin J`!
    have hmain_c2 : H_main.c2 idx.val =
        ∑ zs : Fin K → Fin J₀ × Fin J,
          (cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) (zs c0) (zs c1) (zs c2) (zs c3) *
           cumulantProdFlatCent hl hJ₀ T (fun i => (zs (krewIdx T i)).1) *
           ∏ c : Fin K, ((p (zs c) : ℝ) : ℂ)) *
          (prod4Jet (fun e => edgeJet_σ (fun _ => false) e zs)).c2 := by
      have h1 := congrArg Jet2.c2 (hHmain_ev idx)
      dsimp only at h1; rw [h1, ← eUS.sum_comp]
      refine Finset.sum_congr rfl fun us _ => ?_
      have h2 := congrArg Jet2.c2 (hFmain_ev us)
      dsimp only [Jet2.map] at h2 ⊢; rw [h2]
      have hprod_p : (∏ q : Fin (r + 4), ((p (us q) : ℝ) : ℂ)) = ∏ c : Fin K, ((p (eUS us c) : ℝ) : ℂ) := by
        rw [← e4.prod_comp]; refine Finset.prod_congr rfl fun q _ => ?_
        dsimp only [eUS, Equiv.arrowCongr_apply, Equiv.refl_apply]
        exact congrArg (fun x => ((p (us x) : ℝ) : ℂ)) (e4.symm_apply_apply q).symm
      have hc0_eq : us ⟨r, by omega⟩ = eUS us c0 := by
        dsimp only [eUS, Equiv.arrowCongr_apply, Equiv.refl_apply]; congr 1
        exact (e4.symm_apply_eq.mpr (fourPinEquiv_c0 c0 c1 c2 c3 hdist).symm).symm
      have hc1_eq : us ⟨r + 1, by omega⟩ = eUS us c1 := by
        dsimp only [eUS, Equiv.arrowCongr_apply, Equiv.refl_apply]; congr 1
        exact (e4.symm_apply_eq.mpr (fourPinEquiv_c1 c0 c1 c2 c3 hdist).symm).symm
      have hc2_eq : us ⟨r + 2, by omega⟩ = eUS us c2 := by
        dsimp only [eUS, Equiv.arrowCongr_apply, Equiv.refl_apply]; congr 1
        exact (e4.symm_apply_eq.mpr (fourPinEquiv_c2 c0 c1 c2 c3 hdist).symm).symm
      have hc3_eq : us ⟨r + 3, by omega⟩ = eUS us c3 := by
        dsimp only [eUS, Equiv.arrowCongr_apply, Equiv.refl_apply]; congr 1
        exact (e4.symm_apply_eq.mpr (fourPinEquiv_c3 c0 c1 c2 c3 hdist).symm).symm
      rw [hprod_p, hc0_eq, hc1_eq, hc2_eq, hc3_eq, ← hG4_corner (eUS us)]; ring
    have hM_sum_c2 : ∀ (σ : Fin 4 → Bool) (w : (Fin K → Fin J₀) → ℂ),
        (∑ β : Fin (r + 4) → Fin J₀, (((J₀ : ℝ)⁻¹ ^ K : ℝ) : ℂ) * w (fun c => β (e4.symm c)) * (HM σ β).c2 idx.val) =
        ∑ zs : Fin K → Fin J₀ × Fin J,
          (cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) (zs c0) (zs c1) (zs c2) (zs c3) *
           w (fun c => (zs c).1) * ∏ c : Fin K, ((p (zs c) : ℝ) : ℂ)) *
          (prod4Jet (fun e => edgeJet_σ σ e zs)).c2 := fun σ w => by
      rw [← (eBA.trans eUS).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h1 := congrArg Jet2.c2 (hHM_ev σ β idx)
      dsimp only at h1; rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun as _ => ?_
      have h2 := congrArg Jet2.c2 (hFM_ev σ β as)
      dsimp only [Jet2.map] at h2 ⊢; rw [h2]
      have hJ_cancel : (((J₀ : ℝ)⁻¹ ^ K : ℝ) : ℂ) *
          (∏ q : Fin (r + 4), (((J₀ : ℝ) * p (β q, as q) : ℝ) : ℂ)) =
          ∏ c : Fin K, ((p (eUS (eBA (β, as)) c) : ℝ) : ℂ) := by
        have h1' : (∏ q : Fin (r + 4), (((J₀ : ℝ) * p (β q, as q) : ℝ) : ℂ)) =
            (((J₀ : ℝ) ^ K : ℝ) : ℂ) * ∏ q : Fin (r + 4), ((p (eBA (β, as) q) : ℝ) : ℂ) := by
          simp_rw [Complex.ofReal_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hr4, Complex.ofReal_pow]; rfl
        rw [h1', ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ hJ₀p.ne', one_pow, Complex.ofReal_one, one_mul]
        rw [← e4.prod_comp]; refine Finset.prod_congr rfl fun q _ => ?_
        dsimp only [eUS, Equiv.arrowCongr_apply, Equiv.refl_apply]
        exact congrArg (fun x => ((p (eBA (β, as) x) : ℝ) : ℂ)) (e4.symm_apply_apply q).symm
      have hc0_eq : as ⟨r, by omega⟩ = (eUS (eBA (β, as)) c0).2 := by
        dsimp only [eUS, eBA, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk]; congr 1
        exact (e4.symm_apply_eq.mpr (fourPinEquiv_c0 c0 c1 c2 c3 hdist).symm).symm
      have hc1_eq : as ⟨r + 1, by omega⟩ = (eUS (eBA (β, as)) c1).2 := by
        dsimp only [eUS, eBA, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk]; congr 1
        exact (e4.symm_apply_eq.mpr (fourPinEquiv_c1 c0 c1 c2 c3 hdist).symm).symm
      have hc2_eq : as ⟨r + 2, by omega⟩ = (eUS (eBA (β, as)) c2).2 := by
        dsimp only [eUS, eBA, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk]; congr 1
        exact (e4.symm_apply_eq.mpr (fourPinEquiv_c2 c0 c1 c2 c3 hdist).symm).symm
      have hc3_eq : as ⟨r + 3, by omega⟩ = (eUS (eBA (β, as)) c3).2 := by
        dsimp only [eUS, eBA, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.coe_fn_mk]; congr 1
        exact (e4.symm_apply_eq.mpr (fourPinEquiv_c3 c0 c1 c2 c3 hdist).symm).symm
      have hβ_eq : (fun c => β (e4.symm c)) = (fun c => (eUS (eBA (β, as)) c).1) := rfl
      simp only [Equiv.trans_apply]
      rw [hc0_eq, hc1_eq, hc2_eq, hc3_eq, hβ_eq, ← hG4_corner (eUS (eBA (β, as))), ← hJ_cancel]; ring
    have hec_c2 : H_err_cum.c2 idx.val =
        ∑ zs : Fin K → Fin J₀ × Fin J,
          (cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) (zs c0) (zs c1) (zs c2) (zs c3) *
           (cumulantProdFlat J₀ m T (fun i => (zs (krewIdx T i)).1) -
            cumulantProdFlatCent hl hJ₀ T (fun i => (zs (krewIdx T i)).1)) *
           ∏ c : Fin K, ((p (zs c) : ℝ) : ℂ)) *
          (prod4Jet (fun e => edgeJet_σ (fun _ => false) e zs)).c2 := by
      have h1 := hM_sum_c2 (fun _ => false) (fun β' => cumulantProdFlat J₀ m T (β' ∘ krewIdx T) -
        cumulantProdFlatCent hl hJ₀ T (β' ∘ krewIdx T))
      exact h1
    have hes_c2 : H_err_sym.c2 idx.val =
        ∑ zs : Fin K → Fin J₀ × Fin J,
          cornerWeight idx zs * ∑ σ ∈ S_ne, (prod4Jet (fun e => edgeJet_σ σ e zs)).c2 := by
      dsimp only [H_err_sym, H_err_sym_one, hsKJet2Smul]
      have hper : ∀ σ ∈ S_ne,
          (∑ β, wCumFull β * (HM σ β).c2 idx.val) =
          ∑ zs : Fin K → Fin J₀ × Fin J, cornerWeight idx zs * (prod4Jet (fun e => edgeJet_σ σ e zs)).c2 := fun σ _ =>
        hM_sum_c2 σ (fun β' => cumulantProdFlat J₀ m T (β' ∘ krewIdx T))
      rw [Finset.sum_congr rfl hper, Finset.sum_comm]
      refine Finset.sum_congr rfl fun zs _ => (Finset.mul_sum _ _ _).symm
    -- Expand `prod4Jet (fun e => edgeUnmaskedJet e zs) = ∑ σ : Fin 4 → Bool, prod4Jet (fun e => edgeJet_σ σ e zs)`!
    have hexpand4 : ∀ zs : Fin K → Fin J₀ × Fin J,
        (prod4Jet (fun e => edgeUnmaskedJet e zs)).c2 =
        (prod4Jet (fun e => edgeJet_σ (fun _ => false) e zs)).c2 +
        ∑ σ ∈ S_ne, (prod4Jet (fun e => edgeJet_σ σ e zs)).c2 := fun zs => by
      have hsplit_e : ∀ e : Fin 4,
          edgeUnmaskedJet e zs = (edgeJet_σ (fun _ => false) e zs).add (edgeJet_σ (fun _ => true) e zs) := fun e => by
        ext <;> simp [edgeUnmaskedJet, edgeJet_σ, Jet2.add, Jet2.mul] <;> ring
      have h4 : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 : Jet2 ℂ),
          ((((a0.add b0).mul (a1.add b1)).mul ((a2.add b2).mul (a3.add b3)))).c2 =
          ∑ σ : Fin 4 → Bool,
            (((if σ 0 then b0 else a0).mul (if σ 1 then b1 else a1)).mul
             ((if σ 2 then b2 else a2).mul (if σ 3 then b3 else a3))).c2 := fun a0 b0 a1 b1 a2 b2 a3 b3 => by
        let e4b : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
          { toFun := fun ⟨x0, x1, x2, x3⟩ j => ![x0, x1, x2, x3] j
            invFun := fun σ => ⟨σ 0, σ 1, σ 2, σ 3⟩
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun σ => funext fun j => by fin_cases j <;> rfl }
        rw [← e4b.sum_comp]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, e4b, Equiv.coe_fn_mk]
        simp only [Jet2.add, Jet2.mul, ↓reduceIte, Bool.false_eq_true, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        ring
      have htot := h4 (edgeJet_σ (fun _ => false) 0 zs) (edgeJet_σ (fun _ => true) 0 zs)
        (edgeJet_σ (fun _ => false) 1 zs) (edgeJet_σ (fun _ => true) 1 zs)
        (edgeJet_σ (fun _ => false) 2 zs) (edgeJet_σ (fun _ => true) 2 zs)
        (edgeJet_σ (fun _ => false) 3 zs) (edgeJet_σ (fun _ => true) 3 zs)
      have hlhs : (prod4Jet (fun e => edgeUnmaskedJet e zs)).c2 =
          ((((edgeJet_σ (fun _ => false) 0 zs).add (edgeJet_σ (fun _ => true) 0 zs)).mul
            ((edgeJet_σ (fun _ => false) 1 zs).add (edgeJet_σ (fun _ => true) 1 zs))).mul
           (((edgeJet_σ (fun _ => false) 2 zs).add (edgeJet_σ (fun _ => true) 2 zs)).mul
            ((edgeJet_σ (fun _ => false) 3 zs).add (edgeJet_σ (fun _ => true) 3 zs)))).c2 := by
        dsimp only [prod4Jet]; rw [hsplit_e 0, hsplit_e 1, hsplit_e 2, hsplit_e 3]
      rw [hlhs, htot]
      have hcond : ∀ σ : Fin 4 → Bool,
          (((if σ 0 then edgeJet_σ (fun _ => true) 0 zs else edgeJet_σ (fun _ => false) 0 zs).mul
            (if σ 1 then edgeJet_σ (fun _ => true) 1 zs else edgeJet_σ (fun _ => false) 1 zs)).mul
           ((if σ 2 then edgeJet_σ (fun _ => true) 2 zs else edgeJet_σ (fun _ => false) 2 zs).mul
            (if σ 3 then edgeJet_σ (fun _ => true) 3 zs else edgeJet_σ (fun _ => false) 3 zs))).c2 =
          (prod4Jet (fun e => edgeJet_σ σ e zs)).c2 := fun σ => by
        have h1 : ∀ e : Fin 4, (if σ e then edgeJet_σ (fun _ => true) e zs else edgeJet_σ (fun _ => false) e zs) =
            edgeJet_σ σ e zs := fun e => by cases h : σ e <;> simp [edgeJet_σ, h]
        dsimp only [prod4Jet]; rw [h1 0, h1 1, h1 2, h1 3]
      simp_rw [hcond]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin 4 => false))]
      apply congrArg ((prod4Jet (fun e => edgeJet_σ (fun _ => false) e zs)).c2 + ·)
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp only [S_ne, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      constructor
      · intro hne; by_contra hall; push_neg at hall
        exact hne (funext fun e => by cases h : σ e; rfl; exact (hall e h).elim)
      · rintro ⟨e, he⟩ h0; have := congrFun h0 e; simp [he] at this
    dsimp only [H_unmask, Jet2.add, J_unmask]
    simp only [Pi.add_apply]
    rw [hmain_c2, hec_c2, hes_c2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun zs _ => by
      rw [hexpand4 zs]; dsimp only [cornerWeight]; ring
  -- Step 4: Conclude by triangle inequality on `hsNorm s`!
  refine ⟨J_mask, hHasJet_mask, ?_⟩
  have hrew : (fun idx : HeadIdx4 h => (J_mask idx).c2) =
      (fun idx => (J_unmask idx).c2) + (fun idx => (J_mask idx).c2 - (J_unmask idx).c2) :=
    funext fun idx => by simp
  rw [hrew]
  have hunm_norm : hsNorm s (fun idx : HeadIdx4 h => (J_unmask idx).c2) ≤
      C_main_v * B_N ^ 4 * B_N0 ^ r + C_err_v * B_M ^ 4 * B_M0 ^ r * (1 + B_M0) ^ 4 * ε₂ := by
    have heq_fn : (fun idx : HeadIdx4 h => (J_unmask idx).c2) = fun idx : HeadIdx4 h => H_unmask.c2 idx.val :=
      funext fun idx => (hHunmask_eq idx).symm
    rw [heq_fn]
    exact (hsKJet2ToHead4_c2_hsNorm_le s h hHunmask_is_bd.1).trans hHunmask_is_bd.2
  have htri := hsNorm_add_le s (fun idx : HeadIdx4 h => (J_unmask idx).c2)
    (fun idx : HeadIdx4 h => (J_mask idx).c2 - (J_unmask idx).c2)
  linarith

/-- **Deterministic Uniform Hessian of `modelFourCycleFlat` on `wtPM_pos`:**
combines `symAlpha_symBeta_jet2_decomp`, `distinctCactus_jet2_bound` (summed over all 16 edge-flag tuples
and finite `DistinctCorners` cacti), `modelFourCycleFlat_hasJet2_eq_distinct`, `contDiffAt_two_modelFourCycleFlat`,
and `norm_fderiv2_le_of_diag_jet2` into ONE head-independent second-derivative bound! -/
theorem modelFourCycleFlat_deterministic_hessian {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 3 ≤ s) :
    ∃ (r_flat δ_flat C_main_tot C_err_tot C_diag_tot : ℝ),
      0 < r_flat ∧ 0 < δ_flat ∧ 0 < C_main_tot ∧ 0 < C_err_tot ∧ 0 < C_diag_tot ∧
      ∀ {J₀ J h : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) {τ b : ℝ},
        1 ≤ τ → 0 < b → τ * b ≤ 1 →
        ∀ (m : List (Fin J₀) → ℂ)
          (_hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
          (_hm_rev : ∀ l : List (Fin J₀), m l.reverse = star (m l))
          (_hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
          (_hdisc_le1 : coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) ≤ 1)
          {B_N0 B_N B_M0 B_M : ℝ}
          (_hBN0_nn : 0 ≤ B_N0) (_hBN0_le : B_N0 ≤ hs1AlgConst lam s + 1)
          (_hBN_nn : 0 ≤ B_N) (_hBN_le : B_N ≤ hs1AlgConst lam s + 1)
          (_hBM0_nn : 0 ≤ B_M0) (_hBM_nn : 0 ≤ B_M)
          (_hopN0 : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b 0 G) ∧
            hs1Norm s (opN hl hJ₀ hJ τ b 0 G) ≤ B_N0 * hs2Norm s G)
          (_hopN : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ τ b h G) ∧
            hs1Norm s (opN hl hJ₀ hJ τ b h G) ≤ B_N * hs2Norm s G)
          (_hopM0 : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b 0 α f) ∧
            hs1Norm s (opM hl hJ₀ hJ τ b 0 α f) ≤ B_M0 * hs1Norm s f)
          (_hopM : ∀ (α : Fin J₀) (f : ℕ → ℂ), IsHs1 s f → IsHs1 s (opM hl hJ₀ hJ τ b h α f) ∧
            hs1Norm s (opM hl hJ₀ hJ τ b h α f) ≤ B_M * hs1Norm s f)
          (_hsmall_err : (1 + B_M0) ^ 4 * (coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) +
            (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2) ≤ δ_flat)
          (ξ : HsHead s h) (_hξ : ‖ξ‖ ≤ r_flat),
        let p := wtPM_pos hl hJ₀ hJ τ b
        let ε₂ := coarseArrayDiscrepancy J₀ m (nativeCoarseMoment hl hJ₀) + (J₀ : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
        ‖fderiv ℝ (fderiv ℝ (modelFourCycleFlat hl (s := s) (h := h) hJ p m)) ξ‖ ≤
          C_main_tot +
          C_err_tot * (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 * ε₂ +
          C_diag_tot * ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹ := by
  obtain ⟨r_sym, δ_sym, M_sym, C_sym, hrs, hδs, hMs, hCs, hsym⟩ := symAlpha_symBeta_jet2_decomp hl hs
  have hper : ∀ (b₁ b₂ b₃ b₄ : Bool) (T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)),
      DistinctCorners b₁ b₂ b₃ b₄ T →
      ∃ C_m C_e C_d : ℝ, 0 < C_m ∧ 0 < C_e ∧ 0 < C_d ∧ _ := fun b₁ b₂ b₃ b₄ T hD =>
    distinctCactus_jet2_bound hl hs b₁ b₂ b₃ b₄ T hD M_sym C_sym δ_sym hMs hCs hδs
  choose Cm Ce Cd hCm_pos hCe_pos hCd_pos hT_spec using hper
  let BNmax : ℝ := max 1 (hs1AlgConst lam s + 1)
  have hBNmax1 : 1 ≤ BNmax := le_max_left _ _
  obtain ⟨sumM, hsumM_def⟩ : ∃ x : ℝ, x = ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
      ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
        if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Cm b₁ b₂ b₃ b₄ T hD else 0 := ⟨_, rfl⟩
  obtain ⟨sumE, hsumE_def⟩ : ∃ x : ℝ, x = ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
      ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
        if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Ce b₁ b₂ b₃ b₄ T hD else 0 := ⟨_, rfl⟩
  obtain ⟨sumD, hsumD_def⟩ : ∃ x : ℝ, x = ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
      ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
        if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Cd b₁ b₂ b₃ b₄ T hD else 0 := ⟨_, rfl⟩
  have hsumM_nn : 0 ≤ sumM := by
    rw [hsumM_def]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs with hD; exact (hCm_pos _ _ _ _ _ hD).le; exact le_rfl
  have hsumE_nn : 0 ≤ sumE := by
    rw [hsumE_def]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs with hD; exact (hCe_pos _ _ _ _ _ hD).le; exact le_rfl
  have hsumD_nn : 0 ≤ sumD := by
    rw [hsumD_def]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs with hD; exact (hCd_pos _ _ _ _ _ hD).le; exact le_rfl
  let C_main_tot : ℝ := 4 * (sumM + 1) * BNmax ^ 12
  let C_err_tot : ℝ := 4 * (sumE + 1)
  let C_diag_tot : ℝ := 4 * (sumD + 1)
  have hCm_tot_pos : 0 < C_main_tot :=
    mul_pos (mul_pos (by norm_num) (by linarith [hsumM_nn])) (pow_pos (by linarith [hBNmax1]) 12)
  have hCe_tot_pos : 0 < C_err_tot := mul_pos (by norm_num) (by linarith [hsumE_nn])
  have hCd_tot_pos : 0 < C_diag_tot := mul_pos (by norm_num) (by linarith [hsumD_nn])
  refine ⟨min r_sym 1, δ_sym, C_main_tot, C_err_tot, C_diag_tot,
    lt_min hrs zero_lt_one, hδs, hCm_tot_pos, hCe_tot_pos, hCd_tot_pos,
    fun {J₀ J h} hJ₀ hJ {τ b} hτ hb hθ1 m hm_cyc hm_rev hm1 hdisc_le1
      {B_N0 B_N B_M0 B_M} hBN0_nn hBN0_le hBN_nn hBN_le hBM0_nn hBM_nn
      hopN0 hopN hopM0 hopM hsmall_err ξ hξ => ?_⟩
  intro p ε₂
  have hξ_r : ‖ξ‖ ≤ r_sym := hξ.trans (min_le_left _ _)
  have hξ_1 : ‖ξ‖ ≤ 1 := hξ.trans (min_le_right _ _)
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hε₂_nn : 0 ≤ ε₂ := add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (mul_nonneg hJ₀p.le (sq_nonneg _))
  -- Positivity of `1 + symC sd u w ξ ξ` (from `hsym` at `v = 0`) → `ContDiffAt ℝ 2`:
  have hpos_all : ∀ u w, 0 < 1 + symC (flatSymData hl (s := s) (h := h) hJ p m) u w ξ ξ :=
    (hsym hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 hsmall_err ξ 0 hξ_r (by simp)).1
  have hcd2 : ContDiffAt ℝ 2 (modelFourCycleFlat hl (s := s) (h := h) hJ p m) ξ :=
    contDiffAt_two_modelFourCycleFlat hl hJ p m ξ hpos_all
  let M_diag : ℝ := (sumM + 1) * BNmax ^ 12 + (sumE + 1) * (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 * ε₂ +
    (sumD + 1) * ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹
  have hM_nn : 0 ≤ M_diag := by
    have h1 : 0 ≤ sumM + 1 := by linarith [hsumM_nn]
    have h2 : 0 ≤ sumE + 1 := by linarith [hsumE_nn]
    have h3 : 0 ≤ sumD + 1 := by linarith [hsumD_nn]
    have h4 : 0 ≤ BNmax := by linarith [hBNmax1]
    exact add_nonneg (add_nonneg (mul_nonneg h1 (pow_nonneg h4 12))
      (mul_nonneg (mul_nonneg (mul_nonneg h2 (pow_nonneg (by linarith) 4)) (pow_nonneg (by linarith) 12)) hε₂_nn))
      (mul_nonneg (mul_nonneg (mul_nonneg h3 (by positivity)) hJ₀p.le) (by positivity))
  -- Apply `norm_fderiv2_le_of_diag_jet2` with `M := M_diag`:
  refine (norm_fderiv2_le_of_diag_jet2 hcd2 hM_nn fun v => ?_).trans_eq (by dsimp only [M_diag, C_main_tot, C_err_tot, C_diag_tot]; ring)
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨Jet2.const (modelFourCycleFlat hl (s := s) (h := h) hJ p m ξ), ?_, by simp [Jet2.const]⟩
    simpa using HasJet2At.const (modelFourCycleFlat hl (s := s) (h := h) hJ p m ξ)
  · -- Rescale to unit direction `u := ‖v‖⁻¹ • v` (`‖u‖ = 1`)!
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : HsHead s h := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']
    obtain ⟨_, alphaNat, betaNat, alphaErr, betaErr, hαn_is, hαn_bd, hβn_is, hβn_bd, hαe, hβe, hjet_sym⟩ :=
      hsym hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1 hBN0_nn hBN0_le hBM0_nn hopN0 hopM0 hsmall_err ξ u hξ_r hu_norm.le
    -- Collect `J_{b₁,b₂,b₃,b₄,T}` for every `DistinctCorners` cactus:
    have hper_inst : ∀ (b₁ b₂ b₃ b₄ : Bool) (T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1)),
        ∃ Jhat : HeadIdx4 h → Jet2 ℂ,
          (∀ idx : HeadIdx4 h,
            HasJet2At (fun t : ℝ =>
              if DistinctCorners b₁ b₂ b₃ b₄ T then
                ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
                  cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
                  ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₄ then (ξ + t • u).toSub.val else 0) u₀ u₃ aux₄ *
                  ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₃ then (ξ + t • u).toSub.val else 0) u₃ u₂ aux₃ *
                  ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₂ then (ξ + t • u).toSub.val else 0) u₂ u₁ aux₂ *
                  ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₁ then (ξ + t • u).toSub.val else 0) u₁ u₀ aux₁ *
                  (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
                   ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod)
              else 0) (Jhat idx)) ∧
          hsNorm s (fun idx => (Jhat idx).c2) ≤
            (if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Cm b₁ b₂ b₃ b₄ T hD else 0) * BNmax ^ 12 +
            (if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Ce b₁ b₂ b₃ b₄ T hD else 0) * (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 * ε₂ +
            (if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Cd b₁ b₂ b₃ b₄ T hD else 0) *
              ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹ := fun b₁ b₂ b₃ b₄ T => by
      by_cases hD : DistinctCorners b₁ b₂ b₃ b₄ T
      · obtain ⟨Jhat, hJ_jet, hJ_bd⟩ := hT_spec b₁ b₂ b₃ b₄ T hD hJ₀ hJ hτ hb hθ1 m hm1 hdisc_le1
          hBN0_nn hBN_nn hBM0_nn hBM_nn hopN0 hopN hopM0 hopM ξ u hξ_1 hu_norm.le
          alphaNat betaNat alphaErr betaErr hsmall_err hαn_is hαn_bd hβn_is hβn_bd hαe hβe hjet_sym
        refine ⟨Jhat, fun idx => by simp only [hD, ↓reduceIte]; exact hJ_jet idx, ?_⟩
        rw [dif_pos hD, dif_pos hD, dif_pos hD]
        have hr_le8 : krewLen T - 4 ≤ 8 := by
          have h1 := krewLen_le T
          have h2 : fourEdgeLen b₁ b₂ b₃ b₄ + 1 ≤ 12 := by cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide
          omega
        have hBN_pow : B_N ^ 4 * B_N0 ^ (krewLen T - 4) ≤ BNmax ^ 12 := by
          have h1 : B_N ^ 4 ≤ BNmax ^ 4 := pow_le_pow_left₀ hBN_nn (hBN_le.trans (le_max_right _ _)) 4
          have h2 : B_N0 ^ (krewLen T - 4) ≤ BNmax ^ 8 :=
            (pow_le_pow_left₀ hBN0_nn (hBN0_le.trans (le_max_right _ _)) _).trans (pow_le_pow_right₀ hBNmax1 hr_le8)
          calc B_N ^ 4 * B_N0 ^ (krewLen T - 4) ≤ BNmax ^ 4 * BNmax ^ 8 := mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = BNmax ^ 12 := by ring
        have hBM_pow : B_M ^ 4 * B_M0 ^ (krewLen T - 4) * (1 + B_M0) ^ 4 ≤ (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 := by
          have h1 : B_M ^ 4 ≤ (1 + B_M) ^ 4 := pow_le_pow_left₀ hBM_nn (by linarith) 4
          have h2 : B_M0 ^ (krewLen T - 4) ≤ (1 + B_M0) ^ 8 :=
            (pow_le_pow_left₀ hBM0_nn (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hr_le8)
          calc B_M ^ 4 * B_M0 ^ (krewLen T - 4) * (1 + B_M0) ^ 4
              ≤ (1 + B_M) ^ 4 * (1 + B_M0) ^ 8 * (1 + B_M0) ^ 4 :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
            _ = (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 := by ring
        have hp1 := mul_le_mul_of_nonneg_left hBN_pow (hCm_pos _ _ _ _ _ hD).le
        have hp2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBM_pow (hCe_pos _ _ _ _ _ hD).le) hε₂_nn
        linarith
      · refine ⟨fun _ => Jet2.const 0, fun idx => by simp only [hD, ↓reduceIte]; exact HasJet2At.const 0, ?_⟩
        rw [dif_neg hD, dif_neg hD, dif_neg hD]
        change hsNorm s (0 : HeadIdx4 h → ℂ) ≤ _
        rw [(hsNorm_eq_zero_iff s).mpr rfl]; ring_nf; exact le_rfl
    choose JT hJT_jet hJT_bd using hper_inst
    -- Sum `JT` over `(b₁, b₂, b₃, b₄, T)` into an opaque variable `J_coord` so `isDefEq` never unfolds `RootedCactus 12`!
    obtain ⟨J_coord, hJ_coord_eq⟩ : ∃ J_coord : HeadIdx4 h → Jet2 ℂ, ∀ idx : HeadIdx4 h,
        J_coord idx =
          ⟨∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool, ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1), (JT b₁ b₂ b₃ b₄ T idx).c0,
           ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool, ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1), (JT b₁ b₂ b₃ b₄ T idx).c1,
           ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool, ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1), (JT b₁ b₂ b₃ b₄ T idx).c2⟩ :=
      ⟨_, fun _ => rfl⟩
    have hcoord_jet : ∀ idx : HeadIdx4 h,
        HasJet2At (fun t : ℝ =>
          evalFlatCoord4Pred hl hJ p m DistinctCorners
            (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) (symEdges0 (flatSymData hl hJ p m) (ξ + t • u))
            (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) idx)
          (J_coord idx) := fun idx => by
      have hfun : (fun t : ℝ =>
          evalFlatCoord4Pred hl hJ p m DistinctCorners
            (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) (symEdges0 (flatSymData hl hJ p m) (ξ + t • u))
            (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) idx) =
          fun t : ℝ => ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
            ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
              if DistinctCorners b₁ b₂ b₃ b₄ T then
                ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
                  cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
                  ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₄ then (ξ + t • u).toSub.val else 0) u₀ u₃ aux₄ *
                  ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₃ then (ξ + t • u).toSub.val else 0) u₃ u₂ aux₃ *
                  ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₂ then (ξ + t • u).toSub.val else 0) u₂ u₁ aux₂ *
                  ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₁ then (ξ + t • u).toSub.val else 0) u₁ u₀ aux₁ *
                  (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
                   ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod)
              else 0 := by
        funext t
        have hswap_elem : ∀ (b₁ b₂ b₃ b₄ : Bool),
            elemFlatFourCycleCoordPred hl hJ p m DistinctCorners b₁ b₂ b₃ b₄
              (if b₁ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u))
              (if b₂ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u))
              (if b₃ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u))
              (if b₄ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u))
              (if b₁ then (ξ + t • u).toSub.val else 0) (if b₂ then (ξ + t • u).toSub.val else 0)
              (if b₃ then (ξ + t • u).toSub.val else 0) (if b₄ then (ξ + t • u).toSub.val else 0) idx =
            ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
              if DistinctCorners b₁ b₂ b₃ b₄ T then
                ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃,
                  cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
                  ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₄ then (ξ + t • u).toSub.val else 0) u₀ u₃ aux₄ *
                  ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₃ then (ξ + t • u).toSub.val else 0) u₃ u₂ aux₃ *
                  ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₂ then (ξ + t • u).toSub.val else 0) u₂ u₁ aux₂ *
                  ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₁ then (ξ + t • u).toSub.val else 0) u₁ u₀ aux₁ *
                  (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
                   ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod)
              else 0 := fun b₁ b₂ b₃ b₄ => by
          unfold elemFlatFourCycleCoordPred geodesicWordMeanFlatProbPred
          have hpullT : ∀ (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J),
              cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
              (∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₄ then (ξ + t • u).toSub.val else 0) u₀ u₃ aux₄ *
               ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₃ then (ξ + t • u).toSub.val else 0) u₃ u₂ aux₃ *
               ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₂ then (ξ + t • u).toSub.val else 0) u₂ u₁ aux₂ *
               ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₁ then (ξ + t • u).toSub.val else 0) u₁ u₀ aux₁ *
               ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
                 if DistinctCorners b₁ b₂ b₃ b₄ T then
                   cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
                   ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod
                 else 0) =
              ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
                if DistinctCorners b₁ b₂ b₃ b₄ T then
                  cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
                  ∑ aux₄ : EdgeAux b₄ J₀ J, edgeFactorWeight hl hJ b₄ (if b₄ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₄ then (ξ + t • u).toSub.val else 0) u₀ u₃ aux₄ *
                  ∑ aux₃ : EdgeAux b₃ J₀ J, edgeFactorWeight hl hJ b₃ (if b₃ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₃ then (ξ + t • u).toSub.val else 0) u₃ u₂ aux₃ *
                  ∑ aux₂ : EdgeAux b₂ J₀ J, edgeFactorWeight hl hJ b₂ (if b₂ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₂ then (ξ + t • u).toSub.val else 0) u₂ u₁ aux₂ *
                  ∑ aux₁ : EdgeAux b₁ J₀ J, edgeFactorWeight hl hJ b₁ (if b₁ then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u)) (if b₁ then (ξ + t • u).toSub.val else 0) u₁ u₀ aux₁ *
                  (cumulantProdFlat J₀ m T (fun i => (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄ i).1) *
                   ((krewerasBlocks T).map fun B => krewerasBlockWeight p (fourEdgeWord hJ b₁ b₂ b₃ b₄ u₀ u₁ u₂ u₃ aux₁ aux₂ aux₃ aux₄) B).prod)
                else 0 := fun u₀ u₁ u₂ u₃ => by
            have h1 : ∀ {α : Type} [Fintype α] (w : α → ℂ) (g : α → RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → ℂ),
                (∑ a : α, w a * ∑ T, g a T) = ∑ T, ∑ a : α, w a * g a T := fun w g => by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            simp_rw [h1]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases hD : DistinctCorners b₁ b₂ b₃ b₄ T
            · simp only [if_pos hD]
            · simp only [if_neg hD, mul_zero, Finset.sum_const_zero]
          have hpullU : ∀ {α : Type} [Fintype α] (g : α → RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1) → ℂ),
              (∑ a : α, ∑ T, g a T) = ∑ T, ∑ a : α, g a T := fun _ => Finset.sum_comm
          have hsum_ite : ∀ (P : Prop) [Decidable P] (g : Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ),
              (∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, if P then g u₀ u₁ u₂ u₃ else 0) =
                if P then ∑ u₀, ∑ u₁, ∑ u₂, ∑ u₃, g u₀ u₁ u₂ u₃ else 0 := fun P _ g => by
            by_cases hP : P <;> simp [hP]
          simp_rw [hpullT]
          simp_rw [hpullU]
          refine Finset.sum_congr rfl fun T _ => ?_
          exact hsum_ite (DistinctCorners b₁ b₂ b₃ b₄ T) _
        have hsum_E0 : ∀ (f : FlatEdgeSpec J₀ J h → ℂ),
            ((symEdges0 (flatSymData hl hJ p m) (ξ + t • u)).map f).sum =
              ∑ b : Bool, f ⟨b, if b then symBeta (flatSymData hl hJ p m) (ξ + t • u) else symAlpha (flatSymData hl hJ p m) (ξ + t • u),
                if b then (ξ + t • u).toSub.val else 0⟩ := fun f => by
          simp only [symEdges0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fintype.sum_bool,
            Bool.false_eq_true, ↓reduceIte]; ring
        unfold evalFlatCoord4Pred
        rw [hsum_E0]; refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [hsum_E0]; refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [hsum_E0]; refine Finset.sum_congr rfl fun b₃ _ => ?_
        rw [hsum_E0]; refine Finset.sum_congr rfl fun b₄ _ => hswap_elem b₁ b₂ b₃ b₄
      rw [hfun, hJ_coord_eq idx]
      exact HasJet2At.finset_sum Finset.univ fun b₁ _ =>
        HasJet2At.finset_sum Finset.univ fun b₂ _ =>
        HasJet2At.finset_sum Finset.univ fun b₃ _ =>
        HasJet2At.finset_sum Finset.univ fun b₄ _ =>
        HasJet2At.finset_sum Finset.univ fun T _ => hJT_jet b₁ b₂ b₃ b₄ T idx
    -- Apply `projCLM` to get `HasJet2At` of `modelFourCycleFlatDistinct (ξ + t • u)`, then transfer via `modelFourCycleFlat_hasJet2_eq_distinct`!
    let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
      LinearMap.toContinuousLinearMap
        { toFun := fun f => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h f, hermCyclicProj_mem h f⟩
          map_add' := fun f g => by apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; simp [map_add]
          map_smul' := fun r f => by apply (HsHead.toSubEquiv s h).injective; apply Subtype.ext; simp [map_smul] }
    have hpi_jet : HasJet2At (fun t : ℝ => fun idx : HeadIdx4 h =>
        evalFlatCoord4Pred hl hJ p m DistinctCorners
          (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) (symEdges0 (flatSymData hl hJ p m) (ξ + t • u))
          (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) (symEdges0 (flatSymData hl hJ p m) (ξ + t • u)) idx)
        ⟨fun idx => (J_coord idx).c0, fun idx => (J_coord idx).c1, fun idx => (J_coord idx).c2⟩ := by
      have hc := fun idx => hcoord_jet idx
      choose f' hf' hf'0 hf'' using fun idx => (hc idx).2
      refine ⟨funext fun idx => (hc idx).1, fun t idx => f' idx t, ?_, funext fun idx => hf'0 idx,
        hasDerivAt_pi.mpr fun idx => hf'' idx⟩
      have hall : ∀ᶠ t in 𝓝 0, ∀ idx : HeadIdx4 h,
          HasDerivAt (fun s => evalFlatCoord4Pred hl hJ p m DistinctCorners
            (symEdges0 (flatSymData hl hJ p m) (ξ + s • u)) (symEdges0 (flatSymData hl hJ p m) (ξ + s • u))
            (symEdges0 (flatSymData hl hJ p m) (ξ + s • u)) (symEdges0 (flatSymData hl hJ p m) (ξ + s • u)) idx)
            (f' idx t) t := Filter.eventually_all.mpr fun idx => hf' idx
      exact hall.mono fun t ht => hasDerivAt_pi.mpr fun idx => ht idx
    have hdist_jet : HasJet2At (fun t : ℝ => modelFourCycleFlatDistinct hl (s := s) (h := h) hJ p m (ξ + t • u))
        ((⟨fun idx => (J_coord idx).c0, fun idx => (J_coord idx).c1, fun idx => (J_coord idx).c2⟩ : Jet2 (HeadIdx4 h → ℂ)).map projCLM) :=
      hpi_jet.comp_clm projCLM
    have hfull_u := modelFourCycleFlat_hasJet2_eq_distinct hl hJ₀ hJ p m hm_cyc hm_rev hm1 ξ u hpos_all hdist_jet
    -- Rescale `t ↦ ‖v‖ * t` (`ξ + (‖v‖ * t) • u = ξ + t • v`)!
    have hscale : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {j : Jet2 E} (a : ℝ),
        HasJet2At f j → HasJet2At (fun t => f (a * t)) ⟨j.c0, a • j.c1, (a ^ 2) • j.c2⟩ := fun {E} _ _ {f} {j} a hf => by
      rcases hf with ⟨h0, f', hf', h1, h2⟩
      have hcont : ContinuousAt (fun t : ℝ => a * t) 0 := continuous_const.mul continuous_id |>.continuousAt
      refine ⟨by simpa using h0, fun t => a • f' (a * t), ?_, by simp [h1], ?_⟩
      · filter_upwards [hcont.eventually (by simpa using hf')] with t ht
        exact ht.scomp t (by simpa using (hasDerivAt_id t).const_mul a)
      · have h2' : HasDerivAt f' ((2 : ℝ) • j.c2) (a * 0) := by simpa only [mul_zero] using h2
        have hcomp := h2'.scomp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul a)
        have hsm := hcomp.const_smul a
        exact hsm.congr_deriv (by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring)
    have hfull_v : HasJet2At (fun t : ℝ => modelFourCycleFlat hl (s := s) (h := h) hJ p m (ξ + t • v))
        ⟨modelFourCycleFlat hl (s := s) (h := h) hJ p m ξ,
         ‖v‖ • projCLM (fun idx => (J_coord idx).c1),
         (‖v‖ ^ 2) • projCLM (fun idx => (J_coord idx).c2)⟩ := by
      have h1 := hscale ‖v‖ hfull_u
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      exact congrArg (modelFourCycleFlat hl (s := s) (h := h) hJ p m)
        (by dsimp only [u]; rw [smul_smul]; congr 2; field_simp [hvp.ne'])
    refine ⟨⟨modelFourCycleFlat hl (s := s) (h := h) hJ p m ξ,
      ‖v‖ • projCLM (fun idx => (J_coord idx).c1),
      (‖v‖ ^ 2) • projCLM (fun idx => (J_coord idx).c2)⟩, hfull_v, ?_⟩
    dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]
    have hproj_norm : ‖projCLM (fun idx => (J_coord idx).c2)‖ ≤ hsNorm s (fun idx => (J_coord idx).c2) := by
      change hsNorm s (hermCyclicProj h (fun idx => (J_coord idx).c2)) ≤ _
      exact hsNorm_hermCyclicProj_le s h _
    have hsum_norm : hsNorm s (fun idx => (J_coord idx).c2) ≤ M_diag := by
      have htri_fin : ∀ {ι : Type} (S : Finset ι) (f : ι → HeadIdx4 h → ℂ),
          hsNorm s (fun idx => ∑ i ∈ S, f i idx) ≤ ∑ i ∈ S, hsNorm s (f i) := fun S f => by
        induction S using Finset.induction_on with
        | empty =>
          change hsNorm s (0 : HeadIdx4 h → ℂ) ≤ 0
          rw [(hsNorm_eq_zero_iff s).mpr rfl]
        | insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hsNorm_add_le s (f a) (fun idx => ∑ i ∈ t, f i idx)).trans (add_le_add le_rfl ih)
      have hc2_eq : (fun idx => (J_coord idx).c2) = fun idx =>
          ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
            ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1), (JT b₁ b₂ b₃ b₄ T idx).c2 :=
        funext fun idx => congrArg Jet2.c2 (hJ_coord_eq idx)
      have h1 : hsNorm s (fun idx => (J_coord idx).c2) ≤
          ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
            ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1), hsNorm s (fun idx => (JT b₁ b₂ b₃ b₄ T idx).c2) := by
        rw [hc2_eq]
        exact (htri_fin Finset.univ _).trans (Finset.sum_le_sum fun _ _ =>
          (htri_fin Finset.univ _).trans (Finset.sum_le_sum fun _ _ =>
            (htri_fin Finset.univ _).trans (Finset.sum_le_sum fun _ _ =>
              (htri_fin Finset.univ _).trans (Finset.sum_le_sum fun _ _ => htri_fin Finset.univ _))))
      refine h1.trans ?_
      have h2 : (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
          ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1), hsNorm s (fun idx => (JT b₁ b₂ b₃ b₄ T idx).c2)) ≤
          sumM * BNmax ^ 12 + sumE * (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 * ε₂ +
          sumD * ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹ := by
        calc _ ≤ ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
              ∑ T : RootedCactus (fourEdgeLen b₁ b₂ b₃ b₄ + 1),
                ((if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Cm b₁ b₂ b₃ b₄ T hD else 0) * BNmax ^ 12 +
                 (if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Ce b₁ b₂ b₃ b₄ T hD else 0) * (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 * ε₂ +
                 (if hD : DistinctCorners b₁ b₂ b₃ b₄ T then Cd b₁ b₂ b₃ b₄ T hD else 0) *
                   ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹) :=
              Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ => Finset.sum_le_sum fun b₃ _ =>
                Finset.sum_le_sum fun b₄ _ => Finset.sum_le_sum fun T _ => hJT_bd b₁ b₂ b₃ b₄ T
          _ = sumM * BNmax ^ 12 + sumE * (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 * ε₂ +
              sumD * ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹ := by
              simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← hsumM_def, ← hsumE_def, ← hsumD_def]
      refine h2.trans ?_; dsimp only [M_diag]
      have ha : 0 ≤ BNmax ^ 12 := by positivity
      have hb' : 0 ≤ (1 + B_M) ^ 4 * (1 + B_M0) ^ 12 * ε₂ := by positivity
      have hc' : 0 ≤ ((h : ℝ) + 1) ^ (4 * s + 6) * (J₀ : ℝ) * (J : ℝ)⁻¹ := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left (hproj_norm.trans hsum_norm) (sq_nonneg ‖v‖)).trans_eq (mul_comm _ _)

/-! #### Part 4E: Master M4B.3b File 2 Endpoint (`modelFourCycleFlatPM_uniform_hessian`) -/

/-- **Master M4B.3b File 2 Endpoint (`modelFourCycleFlatPM_uniform_hessian`):**
On ANY `ComplexLaboratory lam`, with `s ≥ 3` and fixed `r_flat, C_flat > 0` INDEPENDENT of
`D`, `h`, `J₀`, `J`, `θ` (and independent of the laboratory `L` and head schedule `hSeq`!):
for EVERY sublogarithmic head schedule `hSeq : ℕ → ℕ` (`hSeq i / log D_i → 0`), eventually in `i`:
for every `ξ : HsHead s (hSeq i)` with `‖ξ‖ ≤ r_flat`,
`‖fderiv ℝ (fderiv ℝ (modelFourCycleFlat hl (effJ_pos) (wtPM_pos ...) (coarseMoment (effJ0_dvd) (effQ0)))) ξ‖ ≤ C_flat`! -/
theorem modelFourCycleFlatPM_uniform_hessian {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    {s : ℕ} (hs : 3 ≤ s) :
    ∃ (r_flat C_flat : ℝ), 0 < r_flat ∧ 0 < C_flat ∧
      ∀ (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ),
        Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0) →
        ∀ᶠ i in atTop,
          ∀ ξ : HsHead s (hSeq i), ‖ξ‖ ≤ r_flat →
            ‖fderiv ℝ (fderiv ℝ
              (modelFourCycleFlat hl (s := s) (h := hSeq i) (effJ_pos hl c L i)
                (wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (effTau hl c L i) (effB hl c L i))
                (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)))) ξ‖ ≤ C_flat := by
  obtain ⟨r_flat, δ_flat, C_main_tot, C_err_tot, C_diag_tot, hr_pos, hδ_pos, hCm, hCe, hCd, hdet⟩ :=
    modelFourCycleFlat_deterministic_hessian hl hs
  obtain ⟨C_N1, C_N2, C_Nf, hCN1, hCN2, hCNf, hopN_bd⟩ := opN_hs2_bound hl hs
  obtain ⟨C_M, C_Mf, hCM, hCMf, hopM_bd⟩ := opM_hs1_bound hl hs
  refine ⟨r_flat, C_main_tot + 2, hr_pos, by positivity, fun L hSeq hsub => ?_⟩
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hlogD_top : Tendsto (fun i => Real.log (D i : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hDr_top
  -- 1. Helper limits on the selected schedule:
  -- (a) `(h + 1)^{s+4} * d_fine^{1/3} → 0` (via `d_fine ≤ quantileWidthConst * J^{-2/3}` → `d_fine^{1/3} ≤ C * J^{-2/9}`):
  have hlim_df13 : Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ (s + 4) *
      (coarseMeshDiam hl (effJ_pos hl c L i)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have hbase := (sublog_poly_mul_inv_J_tendsto_zero hl hc L hSeq hsub (s + 4)
      (show (0 : ℝ) < 2 / 9 by norm_num)).const_mul ((quantileWidthConst hl) ^ (1 / 3 : ℝ))
    rw [mul_zero] at hbase
    refine squeeze_zero (fun i => mul_nonneg (by positivity) (Real.rpow_nonneg (coarseMeshDiam_nonneg hl _) _))
      (fun i => ?_) hbase
    have hJp : (0 : ℝ) < (effJ hl c L i : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
    have h1 := Real.rpow_le_rpow (coarseMeshDiam_nonneg hl _) (coarseMeshDiam_le hl (effJ_pos hl c L i))
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (quantileWidthConst_pos hl).le (Real.rpow_nonneg hJp.le _), ← Real.rpow_mul hJp.le] at h1
    have hexp : -(2 / 3 : ℝ) * (1 / 3 : ℝ) = -(2 / 9 : ℝ) := by norm_num
    rw [hexp] at h1
    calc ((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl (effJ_pos hl c L i)) ^ (1 / 3 : ℝ)
        ≤ ((hSeq i : ℝ) + 1) ^ (s + 4) * ((quantileWidthConst hl) ^ (1 / 3 : ℝ) * (effJ hl c L i : ℝ) ^ (-(2 / 9 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (quantileWidthConst hl) ^ (1 / 3 : ℝ) * (((hSeq i : ℝ) + 1) ^ (s + 4) * (effJ hl c L i : ℝ) ^ (-(2 / 9 : ℝ))) := by ring
  -- (b) `effJ0 * (h + 1)^{4s+2} * effJ⁻¹ → 0` (via `effJ0 ≤ log D ≤ effJ^{1/2}` eventually):
  have hJ0_le_sqrtJ : ∀ᶠ i in atTop, (effJ0 hl c L i : ℝ) ≤ (effJ hl c L i : ℝ) ^ (1 / 2 : ℝ) := by
    have hll_sq : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa [one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    filter_upwards [eff_eq_selected_eventually hl hc L, prefixReady_eventually hl hc L,
      hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2))),
      (hll_sq.comp hlogD_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 12 * c by positivity))] with i heff hpr hDbig hsq_i
    have hD_gt1 : 1 < (D i : ℝ) := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]) hDbig
    have hlogD_pos : 0 < Real.log (D i : ℝ) := Real.log_pos hD_gt1
    have hll_pos : 0 < Real.log (Real.log (D i : ℝ)) := by
      have h1 : Real.exp 1 < Real.log (D i : ℝ) := by
        rw [← Real.log_exp (Real.exp 1)]
        exact Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num))) hDbig)
      exact Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h1)
    have hJ0p : (0 : ℝ) < (effJ0 hl c L i : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
    have hJp : (0 : ℝ) < (effJ hl c L i : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
    have hD_cast : (2 : ℝ) ^ L.N i = (D i : ℝ) := by dsimp only [D]; push_cast; rfl
    have hJ0_le_log : (effJ0 hl c L i : ℝ) ≤ Real.log (D i : ℝ) := by
      rw [heff.2.1]; simpa [hD_cast, Quenched.dimension] using hpr.2.1.choose_spec.1
    have hJ_eq : (effJ hl c L i : ℝ) = (effJ0 hl c L i : ℝ) *
        (2 : ℝ) ^ ⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ := by
      rw [heff.2.2.1, heff.2.1]; unfold slotsAt; push_cast; rw [hD_cast]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_lo : 12 * c * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)) ≤
        Real.log ((2 : ℝ) ^ ⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊) := by
      rw [Real.log_pow]
      have hc1 := Nat.le_ceil (12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)))
      have hc2 := Nat.le_ceil (c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2)
      have h1 := mul_le_mul_of_nonneg_right hc2 hlog2_pos.le
      rw [div_mul_cancel₀ _ hlog2_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left hc1 hc.le
      rw [← mul_div_assoc, show c * (12 * Real.log (D i : ℝ)) = 12 * c * Real.log (D i : ℝ) by ring] at h2
      linarith
    have hlogJ0_le : Real.log (effJ0 hl c L i : ℝ) ≤
        Real.log ((2 : ℝ) ^ ⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊) := by
      have h1 : Real.log (effJ0 hl c L i : ℝ) ≤ Real.log (Real.log (D i : ℝ)) := Real.log_le_log hJ0p hJ0_le_log
      have h2 : (Real.log (Real.log (D i : ℝ))) ^ 2 ≤ 12 * c * Real.log (D i : ℝ) :=
        ((div_lt_iff₀ hlogD_pos).mp hsq_i).le
      have h3 : Real.log (Real.log (D i : ℝ)) ≤ 12 * c * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)) := by
        rw [le_div_iff₀ hll_pos, ← sq]; exact h2
      exact h1.trans (h3.trans hpow_lo)
    have hJ0_le_pow : (effJ0 hl c L i : ℝ) ≤
        (2 : ℝ) ^ ⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ := by
      rw [← Real.exp_log hJ0p, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ _)]
      exact Real.exp_le_exp.mpr hlogJ0_le
    have hsq_le : (effJ0 hl c L i : ℝ) ^ 2 ≤ (effJ hl c L i : ℝ) := by
      rw [hJ_eq, sq]; exact mul_le_mul_of_nonneg_left hJ0_le_pow hJ0p.le
    calc (effJ0 hl c L i : ℝ) = ((effJ0 hl c L i : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0p.le]; norm_num
      _ ≤ (effJ hl c L i : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num)
  have hlim_diag : Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ (4 * s + 6) *
      (effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)⁻¹) atTop (𝓝 0) := by
    have hbase := sublog_poly_mul_inv_J_tendsto_zero hl hc L hSeq hsub (4 * s + 6) (show (0 : ℝ) < 1 / 2 by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hbase
    filter_upwards [hJ0_le_sqrtJ] with i hJ0_le
    have hJp : (0 : ℝ) < (effJ hl c L i : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
    have hratio : (effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)⁻¹ ≤ (effJ hl c L i : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)⁻¹
          ≤ (effJ hl c L i : ℝ) ^ (1 / 2 : ℝ) * (effJ hl c L i : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]; exact mul_le_mul_of_nonneg_right hJ0_le (by positivity)
        _ = (effJ hl c L i : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hJp]; congr 1; norm_num
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hratio (by positivity)
  -- (c) Slow-schedule `θ^{-P} * ε_tot → 0` for `P = 16 * (s + 2)`, `θ^{-4*(s+2)} * ε_tot → 0`, `θ^{-2*(s+3)} * ε_tot → 0`!
  have hlim_flat16 : Tendsto (fun i => (effTheta hl c L i)⁻¹ ^ (16 * (s + 2)) * selectedEpsilonTotal hl L i) atTop (𝓝 0) :=
    (selectedEpsilonTotal_flat hl L (16 * (s + 2))).congr' (by
      filter_upwards [eff_eq_selected_eventually hl hc L] with i heff; rw [heff.2.2.2.1])
  have hlim_flat4 : Tendsto (fun i => (effTheta hl c L i)⁻¹ ^ (4 * (s + 2)) * selectedEpsilonTotal hl L i) atTop (𝓝 0) :=
    (selectedEpsilonTotal_flat hl L (4 * (s + 2))).congr' (by
      filter_upwards [eff_eq_selected_eventually hl hc L] with i heff; rw [heff.2.2.2.1])
  have hlim_flat2 : Tendsto (fun i => (effTheta hl c L i)⁻¹ ^ (2 * (s + 3)) * selectedEpsilonTotal hl L i) atTop (𝓝 0) :=
    (selectedEpsilonTotal_flat hl L (2 * (s + 3))).congr' (by
      filter_upwards [eff_eq_selected_eventually hl hc L] with i heff; rw [heff.2.2.2.1])
  let C_M1 : ℝ := 1 + C_M + 1
  have hCM1 : 0 < C_M1 := by dsimp only [C_M1]; positivity
  -- 2. Filter all asymptotic smallness events simultaneously!
  filter_upwards [eff_eq_selected_eventually hl hc L, selectedQ0_refAdmitted_eventually hl hc L,
    prefixReady_eventually hl hc L,
    (selectedEpsilonTotal_tendsto_zero hl L).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hlim_df13.eventually (Iic_mem_nhds (show (0 : ℝ) < min (1 / (3 * C_Nf)) (1 / C_Mf) by positivity)),
    hlim_flat4.eventually (Iic_mem_nhds (show (0 : ℝ) < (1 / (3 * C_N1)) ^ 4 by positivity)),
    hlim_flat2.eventually (Iic_mem_nhds (show (0 : ℝ) < (1 / (3 * C_N2)) ^ 2 by positivity)),
    hlim_flat16.eventually (Iic_mem_nhds (show (0 : ℝ) < min (δ_flat / (2 * C_M1 ^ 4)) (1 / (2 * C_err_tot * C_M1 ^ 16)) by positivity)),
    hlim_diag.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / C_diag_tot by positivity))]
    with i heff hsel hpr hε_le1 hdf13 hfl4 hfl2 hfl16 hdiag_i
  have hDnat : 0 < 2 ^ L.N i := Nat.two_pow_pos (L.N i)
  have hJ₀ := effJ0_pos hl c L i
  have hJ := effJ_pos hl c L i
  have hJ₀_ge1 : (1 : ℝ) ≤ (effJ0 hl c L i : ℝ) := by exact_mod_cast hJ₀
  have hτ1 : 1 ≤ effTau hl c L i := by
    rw [heff.2.2.2.2.2]; unfold selectedTau slowScheduleTau
    have h1 : (1 : ℝ) ≤ Real.log ((Quenched.dim (L.N i) : ℝ) + Real.exp 1) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((Quenched.dim (L.N i) : ℝ) + Real.exp 1) :=
          Real.log_le_log (Real.exp_pos 1) (by linarith [Nat.cast_nonneg (α := ℝ) (Quenched.dim (L.N i))])
    linarith
  have hb0 : 0 < effB hl c L i := by rw [heff.2.2.2.2.1]; exact slowScheduleB_pos (selectedEpsilonTotal_pos hl L i) _
  have hθ_eq : effTau hl c L i * effB hl c L i = effTheta hl c L i := by
    rw [heff.2.2.2.2.2, heff.2.2.2.2.1, heff.2.2.2.1]; exact slowSchedule_tau_mul_b _ _
  have hθ1 : effTau hl c L i * effB hl c L i ≤ 1 := by
    rw [hθ_eq, heff.2.2.2.1]; exact slowScheduleTheta_le_one (selectedEpsilonTotal_pos hl L i) _
  have hθp : 0 < effTheta hl c L i := by rw [← hθ_eq]; positivity
  have hθinv_ge1 : 1 ≤ (effTheta hl c L i)⁻¹ := (one_le_inv₀ hθp).mpr (hθ_eq ▸ hθ1)
  -- Calibration of `effQ0` (`hm_cyc`, `hm_rev`, `hm1`) + `coarseArrayDiscrepancy ≤ ε_tot` + `J₀ d₀² ≤ ε_tot`:
  have hcal : CoarseBlockCalibrated (effJ0_dvd hl c L i) (effQ0 hl c L i) := by
    obtain ⟨hdiv_s, hcal_s⟩ := hsel.2
    have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hd1 : J₀₁ ∣ 2 ^ L.N i) (hd2 : J₀₂ ∣ 2 ^ L.N i),
        CoarseBlockCalibrated hd2 (selectedQ0 hl c L i) → CoarseBlockCalibrated hd1 (effQ0 hl c L i) := by
      intro _ _ h1 _ _ h; subst h1; exact h
    exact hgen heff.2.1 (effJ0_dvd hl c L i) hdiv_s hcal_s
  have h12 := coarseBlockCalibrated_cumulant1_and_2 hDnat hJ₀ (effJ0_dvd hl c L i) hcal
  have hm_cyc : ∀ (a : Fin (effJ0 hl c L i)) (l : List (Fin (effJ0 hl c L i))),
      coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i) (a :: l) =
      coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i) (l ++ [a]) :=
    coarseMoment_cyclic (effJ0_dvd hl c L i) (effQ0 hl c L i)
  have hm_rev : ∀ l : List (Fin (effJ0 hl c L i)),
      coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i) l.reverse =
      star (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i) l) := fun l => by
    cases l with
    | nil => simp [coarseMoment, listWordProd, Matrix.trace_one]
    | cons a t =>
      rw [List.reverse_cons, ← hm_cyc a t.reverse, coarseMoment_herm_rev (effJ0_dvd hl c L i) hcal.1]
  have hdisc_le : coarseArrayDiscrepancy (effJ0 hl c L i)
      (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) (nativeCoarseMoment hl hJ₀) ≤
      selectedEpsilonTotal hl L i := by
    have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hJ₀₁ : 0 < J₀₁) (hJ₀₂ : 0 < J₀₂)
        (hd1 : J₀₁ ∣ 2 ^ L.N i) (hd2 : J₀₂ ∣ 2 ^ L.N i),
        coarseArrayDiscrepancy J₀₂ (coarseMoment hd2 (selectedQ0 hl c L i)) (nativeCoarseMoment hl hJ₀₂) ≤
          selectedEpsilonTotal hl L i →
        coarseArrayDiscrepancy J₀₁ (coarseMoment hd1 (effQ0 hl c L i)) (nativeCoarseMoment hl hJ₀₁) ≤
          selectedEpsilonTotal hl L i := by
      intro _ _ h1 _ _ _ _ h; subst h1; exact h
    refine hgen heff.2.1 hJ₀ (Nat.two_pow_pos _) (effJ0_dvd hl c L i)
      (by simpa [Quenched.dimension] using hpr.2.1.choose) ?_
    have hdiv_sel : 2 ^ selectedStage hl L i ∣ Quenched.dim (L.N i) := hpr.2.1.choose
    have hdiv2 : 2 ^ selectedStage hl L i ∣ 2 ^ L.N i := by simpa [Quenched.dimension] using hdiv_sel
    have hq_eq : selectedQ0 hl c L i =
        reindexDim (Quenched.dimension (L.N i)) (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
      unfold selectedQ0; rw [dif_pos hpr]
    have hm_eq : coarseMoment hdiv2 (selectedQ0 hl c L i) =
        coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
      funext αs; rw [hq_eq]
      have hre : ∀ {D₁ D₂ : ℕ} (h : D₁ = D₂) (ha : 2 ^ selectedStage hl L i ∣ D₁) (hb : 2 ^ selectedStage hl L i ∣ D₂)
          (Q : CMatrix (Fin D₁) (Fin D₁)), coarseMoment hb (reindexDim h Q) αs = coarseMoment ha Q αs := by
        intro _ _ h _ _ _; subst h; rfl
      exact hre (Quenched.dimension (L.N i)) hdiv_sel hdiv2 _
    rw [hm_eq]; unfold selectedEpsilonTotal; dsimp only; rw [dif_pos hdiv_sel]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hJ0d0_le : (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2 ≤ selectedEpsilonTotal hl L i := by
    have hd0_eq : (effJ0 hl c L i : ℝ) * coarseMeshDiam hl hJ₀ ^ 2 =
        ((2 ^ selectedStage hl L i : ℕ) : ℝ) * coarseMeshDiam hl (Nat.two_pow_pos (selectedStage hl L i)) ^ 2 := by
      have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hJ₀₁ : 0 < J₀₁) (hJ₀₂ : 0 < J₀₂),
          (J₀₁ : ℝ) * coarseMeshDiam hl hJ₀₁ ^ 2 = (J₀₂ : ℝ) * coarseMeshDiam hl hJ₀₂ ^ 2 := by
        intro _ _ h1 _ _; subst h1; rfl
      exact hgen heff.2.1 hJ₀ (Nat.two_pow_pos _)
    rw [hd0_eq]; unfold selectedEpsilonTotal; exact (le_max_right _ _).trans (le_max_left _ _)
  have hd0_sq_le : (coarseMeshDiam hl hJ₀) ^ 2 ≤ selectedEpsilonTotal hl L i :=
    (le_mul_of_one_le_left (sq_nonneg _) hJ₀_ge1).trans hJ0d0_le
  -- Bounds on `opN ... 0`, `opN ... (hSeq i)`, `opM ... 0`, `opM ... (hSeq i)`:
  have hN1_le : C_N1 * (effTau hl c L i * effB hl c L i) ^ (-(s + 2 : ℤ)) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) ≤ 1 / 3 := by
    rw [hθ_eq, show (effTheta hl c L i) ^ (-(s + 2 : ℤ)) = (effTheta hl c L i)⁻¹ ^ (s + 2) by
      rw [show -(s + 2 : ℤ) = -((s + 2 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast, inv_pow]]
    have hpow4 : ((effTheta hl c L i)⁻¹ ^ (s + 2) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) ^ 4 ≤ (1 / (3 * C_N1)) ^ 4 := by
      have hd4 : ((coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) ^ 4 = (coarseMeshDiam hl hJ₀) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (coarseMeshDiam_nonneg hl hJ₀)]; norm_num
      rw [mul_pow, ← pow_mul, hd4, show (s + 2) * 4 = 4 * (s + 2) by ring]
      exact (mul_le_mul_of_nonneg_left hd0_sq_le (by positivity)).trans hfl4
    have hroot : (effTheta hl c L i)⁻¹ ^ (s + 2) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ) ≤ 1 / (3 * C_N1) := by
      by_contra hgt; push_neg at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by decide : 4 ≠ 0); linarith
    calc C_N1 * (effTheta hl c L i)⁻¹ ^ (s + 2) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)
        = C_N1 * ((effTheta hl c L i)⁻¹ ^ (s + 2) * (coarseMeshDiam hl hJ₀) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ C_N1 * (1 / (3 * C_N1)) := mul_le_mul_of_nonneg_left hroot hCN1.le
      _ = 1 / 3 := by field_simp [hCN1.ne']
  have hN2_le : C_N2 * (effTau hl c L i * effB hl c L i) ^ (-(s + 3 : ℤ)) * coarseMeshDiam hl hJ₀ ≤ 1 / 3 := by
    rw [hθ_eq, show (effTheta hl c L i) ^ (-(s + 3 : ℤ)) = (effTheta hl c L i)⁻¹ ^ (s + 3) by
      rw [show -(s + 3 : ℤ) = -((s + 3 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast, inv_pow]]
    have hpow2 : ((effTheta hl c L i)⁻¹ ^ (s + 3) * coarseMeshDiam hl hJ₀) ^ 2 ≤ (1 / (3 * C_N2)) ^ 2 := by
      rw [mul_pow, ← pow_mul, show (s + 3) * 2 = 2 * (s + 3) by ring]
      exact (mul_le_mul_of_nonneg_left hd0_sq_le (by positivity)).trans hfl2
    have hroot : (effTheta hl c L i)⁻¹ ^ (s + 3) * coarseMeshDiam hl hJ₀ ≤ 1 / (3 * C_N2) := by
      by_contra hgt; push_neg at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by decide : 2 ≠ 0); linarith
    calc C_N2 * (effTheta hl c L i)⁻¹ ^ (s + 3) * coarseMeshDiam hl hJ₀
        = C_N2 * ((effTheta hl c L i)⁻¹ ^ (s + 3) * coarseMeshDiam hl hJ₀) := by ring
      _ ≤ C_N2 * (1 / (3 * C_N2)) := mul_le_mul_of_nonneg_left hroot hCN2.le
      _ = 1 / 3 := by field_simp [hCN2.ne']
  have hNf_h_le : C_Nf * ((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) ≤ 1 / 3 := by
    have h1 := hdf13.trans (min_le_left _ _)
    calc C_Nf * ((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)
        = C_Nf * (((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ C_Nf * (1 / (3 * C_Nf)) := mul_le_mul_of_nonneg_left h1 hCNf.le
      _ = 1 / 3 := by field_simp [hCNf.ne']
  have hNf_0_le : C_Nf * ((0 : ℕ) + 1 : ℝ) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) ≤ 1 / 3 := by
    have h1 : ((0 : ℕ) + 1 : ℝ) ^ (s + 4) ≤ ((hSeq i : ℝ) + 1) ^ (s + 4) :=
      pow_le_pow_left₀ (by norm_num) (by simp [Nat.cast_nonneg]) (s + 4)
    have h2 : C_Nf * ((0 : ℕ) + 1 : ℝ) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) ≤
        C_Nf * ((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) := by
      have hnn := Real.rpow_nonneg (coarseMeshDiam_nonneg hl hJ) (1 / 3 : ℝ); gcongr
    exact h2.trans hNf_h_le
  have hMf_h_le : C_Mf * ((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) ≤ 1 := by
    have h1 := hdf13.trans (min_le_right _ _)
    calc C_Mf * ((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)
        = C_Mf * (((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ C_Mf * (1 / C_Mf) := mul_le_mul_of_nonneg_left h1 hCMf.le
      _ = 1 := by field_simp [hCMf.ne']
  have hMf_0_le : C_Mf * ((0 : ℕ) + 1 : ℝ) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) ≤ 1 := by
    have h1 : ((0 : ℕ) + 1 : ℝ) ^ (s + 4) ≤ ((hSeq i : ℝ) + 1) ^ (s + 4) :=
      pow_le_pow_left₀ (by norm_num) (by simp [Nat.cast_nonneg]) (s + 4)
    have h2 : C_Mf * ((0 : ℕ) + 1 : ℝ) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) ≤
        C_Mf * ((hSeq i : ℝ) + 1) ^ (s + 4) * (coarseMeshDiam hl hJ) ^ (1 / 3 : ℝ) := by
      have hnn := Real.rpow_nonneg (coarseMeshDiam_nonneg hl hJ) (1 / 3 : ℝ); gcongr
    exact h2.trans hMf_h_le
  let B_N_val : ℝ := hs1AlgConst lam s + 1
  let B_M_val : ℝ := (C_M + 1) * (effTheta hl c L i)⁻¹ ^ (s + 2)
  have h1BM_le : 1 + B_M_val ≤ C_M1 * (effTheta hl c L i)⁻¹ ^ (s + 2) := by
    have hge1 : 1 ≤ (effTheta hl c L i)⁻¹ ^ (s + 2) := one_le_pow₀ hθinv_ge1
    dsimp only [B_M_val, C_M1]; linarith
  have hopN0_i : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ (effTau hl c L i) (effB hl c L i) 0 G) ∧
      hs1Norm s (opN hl hJ₀ hJ (effTau hl c L i) (effB hl c L i) 0 G) ≤ B_N_val * hs2Norm s G := fun G hG => by
    have hb := hopN_bd hJ₀ hJ hτ1 hb0 hθ1 0 hG
    refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_right (by dsimp only [B_N_val]; linarith [hN1_le, hN2_le, hNf_0_le]) (hs2Norm_nonneg s G))⟩
  have hopNh_i : ∀ G : ℕ → ℕ → ℂ, IsHs2 s G → IsHs1 s (opN hl hJ₀ hJ (effTau hl c L i) (effB hl c L i) (hSeq i) G) ∧
      hs1Norm s (opN hl hJ₀ hJ (effTau hl c L i) (effB hl c L i) (hSeq i) G) ≤ B_N_val * hs2Norm s G := fun G hG => by
    have hb := hopN_bd hJ₀ hJ hτ1 hb0 hθ1 (hSeq i) hG
    refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_right (by dsimp only [B_N_val]; linarith [hN1_le, hN2_le, hNf_h_le]) (hs2Norm_nonneg s G))⟩
  have hopM0_i : ∀ (α : Fin (effJ0 hl c L i)) (f : ℕ → ℂ), IsHs1 s f →
      IsHs1 s (opM hl hJ₀ hJ (effTau hl c L i) (effB hl c L i) 0 α f) ∧
      hs1Norm s (opM hl hJ₀ hJ (effTau hl c L i) (effB hl c L i) 0 α f) ≤ B_M_val * hs1Norm s f := fun α f hf => by
    have hb := hopM_bd hJ₀ hJ hτ1 hb0 hθ1 0 α hf
    refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_right ?_ (hs1Norm_nonneg s f))⟩
    rw [hθ_eq, show (effTheta hl c L i) ^ (-(s + 2 : ℤ)) = (effTheta hl c L i)⁻¹ ^ (s + 2) by
      rw [show -(s + 2 : ℤ) = -((s + 2 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast, inv_pow]]
    have hge1 : 1 ≤ (effTheta hl c L i)⁻¹ ^ (s + 2) := one_le_pow₀ hθinv_ge1
    dsimp only [B_M_val]; linarith [hMf_0_le]
  have hopMh_i : ∀ (α : Fin (effJ0 hl c L i)) (f : ℕ → ℂ), IsHs1 s f →
      IsHs1 s (opM hl hJ₀ hJ (effTau hl c L i) (effB hl c L i) (hSeq i) α f) ∧
      hs1Norm s (opM hl hJ₀ hJ (effTau hl c L i) (effB hl c L i) (hSeq i) α f) ≤ B_M_val * hs1Norm s f := fun α f hf => by
    have hb := hopM_bd hJ₀ hJ hτ1 hb0 hθ1 (hSeq i) α hf
    refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_right ?_ (hs1Norm_nonneg s f))⟩
    rw [hθ_eq, show (effTheta hl c L i) ^ (-(s + 2 : ℤ)) = (effTheta hl c L i)⁻¹ ^ (s + 2) by
      rw [show -(s + 2 : ℤ) = -((s + 2 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast, inv_pow]]
    have hge1 : 1 ≤ (effTheta hl c L i)⁻¹ ^ (s + 2) := one_le_pow₀ hθinv_ge1
    dsimp only [B_M_val]; linarith [hMf_h_le]
  have hε₂_le : coarseArrayDiscrepancy (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i))
      (nativeCoarseMoment hl hJ₀) + (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2 ≤
      2 * selectedEpsilonTotal hl L i := by linarith
  have hsmall_err : (1 + B_M_val) ^ 4 * (coarseArrayDiscrepancy (effJ0 hl c L i)
      (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) (nativeCoarseMoment hl hJ₀) +
      (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2) ≤ δ_flat := by
    have hpow : (1 + B_M_val) ^ 4 ≤ C_M1 ^ 4 * (effTheta hl c L i)⁻¹ ^ (16 * (s + 2)) := by
      have h1 := pow_le_pow_left₀ (by dsimp only [B_M_val]; positivity) h1BM_le 4
      rw [mul_pow, ← pow_mul] at h1
      have h2 : (effTheta hl c L i)⁻¹ ^ ((s + 2) * 4) ≤ (effTheta hl c L i)⁻¹ ^ (16 * (s + 2)) :=
        pow_le_pow_right₀ hθinv_ge1 (by omega)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc _ ≤ (C_M1 ^ 4 * (effTheta hl c L i)⁻¹ ^ (16 * (s + 2))) * (2 * selectedEpsilonTotal hl L i) :=
          mul_le_mul hpow hε₂_le (add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (by positivity)) (by positivity)
      _ = (2 * C_M1 ^ 4) * ((effTheta hl c L i)⁻¹ ^ (16 * (s + 2)) * selectedEpsilonTotal hl L i) := by ring
      _ ≤ (2 * C_M1 ^ 4) * (δ_flat / (2 * C_M1 ^ 4)) :=
          mul_le_mul_of_nonneg_left (hfl16.trans (min_le_left _ _)) (by positivity)
      _ = δ_flat := by field_simp [(by positivity : 0 < 2 * C_M1 ^ 4).ne']
  -- 3. Apply `hdet` for every `‖ξ‖ ≤ r_flat`!
  intro ξ hξ
  have hres := hdet hJ₀ hJ hτ1 hb0 hθ1 (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i))
    hm_cyc hm_rev h12.1 (hdisc_le.trans hε_le1)
    (by have := hs1AlgConst_pos hl s; positivity) le_rfl
    (by have := hs1AlgConst_pos hl s; positivity) le_rfl
    (by dsimp only [B_M_val]; positivity) (by dsimp only [B_M_val]; positivity)
    hopN0_i hopNh_i hopM0_i hopMh_i hsmall_err ξ hξ
  have herr_le1 : C_err_tot * (1 + B_M_val) ^ 4 * (1 + B_M_val) ^ 12 *
      (coarseArrayDiscrepancy (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i))
        (nativeCoarseMoment hl hJ₀) + (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2) ≤ 1 := by
    have hpow16 : (1 + B_M_val) ^ 4 * (1 + B_M_val) ^ 12 ≤ C_M1 ^ 16 * (effTheta hl c L i)⁻¹ ^ (16 * (s + 2)) := by
      rw [← pow_add, show 4 + 12 = 16 by rfl]
      have h1 := pow_le_pow_left₀ (by dsimp only [B_M_val]; positivity) h1BM_le 16
      rw [mul_pow, ← pow_mul, show (s + 2) * 16 = 16 * (s + 2) by ring] at h1; exact h1
    calc _ = C_err_tot * ((1 + B_M_val) ^ 4 * (1 + B_M_val) ^ 12) * _ := by ring
      _ ≤ C_err_tot * (C_M1 ^ 16 * (effTheta hl c L i)⁻¹ ^ (16 * (s + 2))) * (2 * selectedEpsilonTotal hl L i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow16 hCe.le) hε₂_le
            (add_nonneg (coarseArrayDiscrepancy_nonneg _ _ _) (by positivity)) (by positivity)
      _ = (2 * C_err_tot * C_M1 ^ 16) * ((effTheta hl c L i)⁻¹ ^ (16 * (s + 2)) * selectedEpsilonTotal hl L i) := by ring
      _ ≤ (2 * C_err_tot * C_M1 ^ 16) * (1 / (2 * C_err_tot * C_M1 ^ 16)) :=
          mul_le_mul_of_nonneg_left (hfl16.trans (min_le_right _ _)) (by positivity)
      _ = 1 := by field_simp [(by positivity : 0 < 2 * C_err_tot * C_M1 ^ 16).ne']
  have hdiag_le1 : C_diag_tot * ((hSeq i : ℝ) + 1) ^ (4 * s + 6) * (effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)⁻¹ ≤ 1 := by
    calc _ = C_diag_tot * (((hSeq i : ℝ) + 1) ^ (4 * s + 6) * (effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)⁻¹) := by ring
      _ ≤ C_diag_tot * (1 / C_diag_tot) := mul_le_mul_of_nonneg_left hdiag_i hCd.le
      _ = 1 := by field_simp [hCd.ne']
  linarith

end ConnectedJetContraction

end SixBirdsBH.Replica.Gravitational.WallChart

