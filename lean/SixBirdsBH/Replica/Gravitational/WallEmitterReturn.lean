import SixBirdsBH.Replica.Gravitational.WallEmitterRates
import SixBirdsBH.Replica.Gravitational.WallEmitterPrefix
import SixBirdsBH.Replica.Gravitational.WallPinchPosterior

/-!
# Selected Physical Emitter Return (`prop:cooling` (iii))

Single-witness assembly of `m4b4_selected_physical_root_return` with
`m4c2_avgTrace_tendsto_nativeConst`, `emitterCoupling_memLp_four_legal`,
`emitter_general_tag_tick_limits`, `emitter_prob_tag_tick_limits`,
`emitter_rates_close_to_avg`, and `constant_quotient_limit`.

Retains the unchanged deterministic prefix, exact four-cycle mean and covariance equations,
uniform chart ceiling, and eventual simple-spectrum/chamber bounds on ONE unpacked witness
`(ξ_b, v_star)`, and returns the frozen ordered-limit statement of `prop:cooling` (iii):
1. At EVERY fixed dimension `D = 2 ^ L.N i` (`∀ i : ℕ`), `IsProbabilityMeasure (μE i)`,
   `MemLp O 4 (μE i)`, `P₁(δ)/δ → A_D`, and `P₁₂(δ)/δ² → Q_D` as `δ ↓ 0` for arbitrary
   `C²` real tags `χ₁, χ₂` (with no support restriction away from zero frequency), plus
   genuine Born posterior probability-measure and conditional-row-average identities on the
   `[0, 1]` probability-tag branch. The scalar spectrum `wSpec` is unchanged at all dimensions,
   the deterministic finite prefix uses the parent legal field arguments `clampInterval`, and
   on the admitted chamber-ready tail `μE i` coincides identically with the uncut `emitterLaw`.
2. In the subsequent source limit `i → ∞`, `D * (A_D - leadingOne hl p) → 0` and
   `D * (Q_D - leadingTwo hl p) → pinchNativeConst hl p`.
3. When `0 < leadingOne hl p`, eventually `0 < A_D` and
   `D * (Q_D / A_D - leadingTwo hl p / leadingOne hl p) → pinchNativeConst hl p / leadingOne hl p`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Replica.Gravitational.WallRoot
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
open Closure.Approximate.MeckesConcentration
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000

private local instance instMeasurableSpaceMatrixComplex_emitterReturn {I : Type*} :
    MeasurableSpace (Matrix I I ℂ) := borel _
private local instance instBorelSpaceMatrixComplex_emitterReturn {I : Type*} :
    BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
private local instance instCompactSpaceUnitaryGroup_emitterReturn {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
private local instance instIsProbFrameHaar_emitterReturn {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
private local instance instMeasurableSpacePerm_emitterReturn {D : ℕ} :
    MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
private local instance instMeasurableSingletonPerm_emitterReturn {D : ℕ} :
    MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

private theorem tendsto_sq_mul_exp_neg_atTop {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun i => ((a i : ℝ) ^ 2) * Real.exp (-(a i : ℝ))) atTop (𝓝 0) := by
  have har : Tendsto (fun i => (a i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hinv : Tendsto (fun i => 6 * ((a i : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_inv_atTop_zero.comp har).const_mul 6
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hinv
  filter_upwards [ha.eventually (eventually_ge_atTop 1)] with i hi
  have hx : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast hi
  have hexp : (a i : ℝ) ^ 3 / 6 ≤ Real.exp (a i : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hx.le 4
    have hterm : (a i : ℝ) ^ 3 / (Nat.factorial 3 : ℝ) ≤ ∑ k ∈ Finset.range 4, (a i : ℝ) ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k => (a i : ℝ) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) (show 3 ∈ Finset.range 4 by decide)
    norm_num [Nat.factorial] at hterm
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  rw [div_le_iff₀ (Real.exp_pos _)]
  have h1 : (a i : ℝ) ^ 2 = (6 * (a i : ℝ)⁻¹) * ((a i : ℝ) ^ 3 / 6) := by field_simp [hx.ne']
  rw [h1]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private theorem contDiff_tag_radius_bound {lam R_0 : ℝ} (hl : 0 < lam) (hR0 : 0 < R_0)
    (p : Tags) (hΦ : 0 < p.Φ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, |x| ≤ R_0 → |y| ≤ R_0 →
      |χ (WallInverse.energy p lam x - WallInverse.energy p lam y)| ≤ M := by
  let R := 2 * unitDrop p lam * R_0
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (drop_pos hl p hΦ).le) hR0.le
  obtain ⟨B, hB⟩ := isCompact_Icc (a := -R) (b := R) |>.exists_bound_of_continuousOn hχ.continuous.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x y hx hy => ?_⟩
  rw [drop_eq]
  have hmem : unitDrop p lam * (y - x) ∈ Icc (-R) R := by
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos (drop_pos hl p hΦ)]
    have hyx : |y - x| ≤ 2 * R_0 := by
      calc |y - x| ≤ |y| + |x| := abs_sub y x
        _ ≤ R_0 + R_0 := add_le_add hy hx
        _ = 2 * R_0 := by ring
    calc unitDrop p lam * |y - x| ≤ unitDrop p lam * (2 * R_0) :=
          mul_le_mul_of_nonneg_left hyx (drop_pos hl p hΦ).le
      _ = R := by dsimp only [R]; ring
  exact le_trans (by simpa [Real.norm_eq_abs] using hB _ hmem) (le_max_left _ _)

private theorem contDiff_tag_chamber_bound {lam : ℝ} (hl : 0 < lam)
    (p : Tags) (hΦ : 0 < p.Φ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |χ (WallInverse.energy p lam x - WallInverse.energy p lam y)| ≤ M :=
  contDiff_tag_radius_bound hl ((wall_pos hl).trans (chamber_large hl)) p hΦ hχ

/-- **M5 Complete Selected Physical Emitter Return (`prop:cooling` (iii)).**
Unpacks `m4b4_selected_physical_root_return` once, constructs the common physical emitter
ensemble `μE i` on `(w, O)` independent of the test tags, and establishes the ordered
limits (`δ ↓ 0` at fixed `D`, then `i → ∞`) for all `C²` real tags (reaching zero frequency),
together with genuine Born posterior identities on the `[0, 1]` probability-tag branch. -/
theorem m5_cooling_tagged_emitter_return (bey : BeyTheorem24)
    (published : MeckesMeckesCor17)
    {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (L : ComplexLaboratory lam)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ) (nc : ResCollarSpec b₀ N l)
    (hm : Measurable l) (hvol : ∀ len, b₀ ≤ len → w len univ = ENNReal.ofReal (wpVolume len))
    (hg : ∀ len, b₀ ≤ len → ∀ᵐ X ∂w len, (∀ j, b₀ ≤ l X j) → marked b₀ len (l X))
    (td : FourPrimaryTargetData lam b₀) :
    let s := physicalHeadSobolev
    let hSeq : ℕ → ℕ := fun i => ceilHead (2 ^ L.N i)
    let A_star := effAStar hl (by decide : 2 ≤ s)
    let G_star := effGStar hl (by decide : 2 ≤ s)
    let P := physicalSourcePoly lam b₀ hl w l nc
    let wSpec := fun D => torusSpectrum hl b₀ (wpProfile w l b₀) D
    let wField := fun D => legalFieldArg lam b₀ hl w l D
    let c_target : ∀ i, HsHead s (hSeq i) := fun i => rawTargetVec lam td.rawIntegral s (hSeq i)
    let a_target : ∀ i, Fin (hSeq i) → HsHead s (hSeq i) :=
      fun i m => capTargetVec lam b₀ td.capKernel s (hSeq i) m
    ∃ (ξ_b : ∀ i, HsHead s (hSeq i)) (v_star : ∀ i, AugHead s (hSeq i)),
      let ξ_total : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i) := fun i X =>
        ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)
      let ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ :=
        fun i X => (ξ_total i X).toSub.val
      let μF := effFactoryMeasure hl c L
      let slotFn : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
          Fin (2 ^ L.N i) → Fin (effJ0 hl c L i) × Fin (effJ hl c L i) :=
        fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)
      let q0 : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
          Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
        fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ_coeff i)
      let μE : ∀ i, Measure (EmitterState (2 ^ L.N i)) := fun i =>
        emitterLawLegal hl h₀ P
          (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
          (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i))
          (wSpec (2 ^ L.N i)) (wField (2 ^ L.N i)) (effJ0_pos hl c L i) (effJ_pos hl c L i) (q0 i)
      -- 1. All-D measurability, Hermitian cyclicity, pointwise chart radius, and unchanged deterministic prefixes
      (∀ i, Continuous (ξ_total i)) ∧
      (∀ i, Measurable (ξ_coeff i)) ∧
      (∀ i X, IsHermCyclic (hSeq i) (ξ_coeff i X)) ∧
      (∀ i X, hsNorm s (ξ_coeff i X) ≤ chartFixedRadius A_star G_star) ∧
      (∀ i, ¬ prefixReady hl c L i →
        effStage hl c L i = 0 ∧ effJ0 hl c L i = 1 ∧ effJ hl c L i = 1 ∧
        effTheta hl c L i = 1 ∧ effQ0 hl c L i = sylvesterRef (L.N i)) ∧
      (∀ᶠ i in atTop, prefixReady hl c L i) ∧
      (∀ i, ¬ tailChamberReady lam b₀ hl w l (2 ^ L.N i) →
        ∀ X k, wField (2 ^ L.N i) X k = clampInterval (bohrRawRadius lam) (wSpec (2 ^ L.N i) X k)) ∧
      (∀ᶠ i in atTop, tailChamberReady lam b₀ hl w l (2 ^ L.N i) ∧
        μE i = emitterLaw hl h₀ P
          (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
          (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i))
          (wSpec (2 ^ L.N i)) (effJ0_pos hl c L i) (effJ_pos hl c L i) (q0 i)) ∧
      -- 2. Exact full-ensemble four-cycle mean and covariance equations on the same witness
      (∀ᶠ i in atTop,
        Integrable (fun w' => avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
          (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w' (ξ_total i w'.1))
          (μF i) ∧
        (∫ w', avgFullFourCycle hl h₀ P (wSpec (2 ^ L.N i))
          (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w' (ξ_total i w'.1)
          ∂μF i) =
          (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0) +
            (((2 ^ L.N i : ℕ) : ℝ)⁻¹ ^ 2) • c_target i ∧
        jointResidual (c := c) hl h₀ P wSpec L hSeq A_star G_star c_target a_target ξ_b i (v_star i) = 0 ∧
        ∀ m : Fin (hSeq i),
          ((2 ^ L.N i : ℕ) : ℝ) •
            (∫ X, centeredClippedMode lam (2 ^ L.N i) m.val X •
              condFullFourCycle (c := c) hl h₀ P wSpec L s hSeq A_star G_star i X (ξ_total i X)
              ∂law lam (2 ^ L.N i)) = a_target i m) ∧
      -- 2b. Uniform pointwise chartCore matrix ceiling and eventual simple-spectrum/chamber bound
      (∃ M_ceil : ℝ, ∀ i ω, chartCore (slotFn i ω) (q0 i ω) (effJ hl c L i) M_ceil) ∧
      (∀ᶠ i in atTop, ∀ᵐ X ∂law lam (2 ^ L.N i),
        StrictMono (wSpec (2 ^ L.N i) X) ∧
        ∀ k, |wSpec (2 ^ L.N i) X k| ≤ chamber lam) ∧
      -- 3. Physical emitter probability law and fourth coupling moment at EVERY fixed dimension (independent of tags)
      (∀ i : ℕ, IsProbabilityMeasure (μE i) ∧
        MemLp (fun x : EmitterState (2 ^ L.N i) => x.2) 4 (μE i)) ∧
      -- 4. Ordered limits for all C² real tags (no support restriction away from zero frequency)
      (∀ (p : Tags), 0 < p.Φ → 0 < p.Ω → ContDiff ℝ 2 p.χ₁ → ContDiff ℝ 2 p.χ₂ →
        let E_of (i : ℕ) (x : EmitterState (2 ^ L.N i)) := emitterEnergy p lam x.1
        let ρ_of (i : ℕ) (x : EmitterState (2 ^ L.N i)) := gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1
        let P1 (i : ℕ) (δ : ℝ) := ∫ x, tickOneWeight (E_of i x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of i x).matrix ∂μE i
        let P12 (i : ℕ) (δ : ℝ) := ∫ x, tickTwoWeight (E_of i x) x.2 p.coupling p.Ω δ p.χ₁ p.χ₂ (ρ_of i x).matrix ∂μE i
        let A_D (i : ℕ) := ∫ x, instOneRate (E_of i x) x.2 p.coupling p.Ω p.χ₁ (ρ_of i x).matrix ∂μE i
        let Q_D (i : ℕ) := ∫ x, instTwoRate (E_of i x) x.2 p.coupling p.Ω p.χ₁ p.χ₂ (ρ_of i x).matrix ∂μE i
        -- (a) Fixed-D right clock limit first, at EVERY finite dimension i : ℕ
        (∀ i : ℕ,
          Tendsto (fun δ => P1 i δ / δ) (𝓝[>] (0 : ℝ)) (𝓝 (A_D i)) ∧
          Tendsto (fun δ => P12 i δ / δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (Q_D i)) ∧
          (0 < A_D i →
            (∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < P1 i δ) ∧
            Tendsto (fun δ => (P12 i δ / P1 i δ) / δ) (𝓝[>] (0 : ℝ)) (𝓝 (Q_D i / A_D i))) ∧
          ((∀ t, p.χ₁ t ∈ Icc (0 : ℝ) 1) → (∀ t, p.χ₂ t ∈ Icc (0 : ℝ) 1) →
            ∀ fallback : ℝ, 0 < A_D i →
              IsProbabilityMeasure (bohrBornPosterior (μE i)
                (fun x => instOneRate (E_of i x) x.2 p.coupling p.Ω p.χ₁ (ρ_of i x).matrix)) ∧
              (∫ x, (if instOneRate (E_of i x) x.2 p.coupling p.Ω p.χ₁ (ρ_of i x).matrix = 0 then fallback
                else instTwoRate (E_of i x) x.2 p.coupling p.Ω p.χ₁ p.χ₂ (ρ_of i x).matrix /
                  instOneRate (E_of i x) x.2 p.coupling p.Ω p.χ₁ (ρ_of i x).matrix)
                ∂bohrBornPosterior (μE i)
                  (fun x => instOneRate (E_of i x) x.2 p.coupling p.Ω p.χ₁ (ρ_of i x).matrix)) =
                Q_D i / A_D i ∧
              (∀ᶠ δ in 𝓝[>] (0 : ℝ),
                0 < P1 i δ ∧
                IsProbabilityMeasure (bohrBornPosterior (μE i)
                  (fun x => tickOneWeight (E_of i x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of i x).matrix)) ∧
                (∫ x, (if tickOneWeight (E_of i x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of i x).matrix = 0 then fallback
                  else tickTwoWeight (E_of i x) x.2 p.coupling p.Ω δ p.χ₁ p.χ₂ (ρ_of i x).matrix /
                    tickOneWeight (E_of i x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of i x).matrix)
                  ∂bohrBornPosterior (μE i)
                    (fun x => tickOneWeight (E_of i x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of i x).matrix)) =
                  P12 i δ / P1 i δ))) ∧
        -- (b) Subsequent large-dimension comparison and frozen prop:cooling (iii) expansions
        Tendsto (fun i => avgTrace p (μF i) (wSpec (2 ^ L.N i)) lam factoryRaw (slotFn i) (q0 i))
          atTop (𝓝 (pinchNativeConst hl p)) ∧
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
          (A_D i - avgFirst hl h₀ p P (μF i) (wSpec (2 ^ L.N i)) factoryRaw (slotFn i) (q0 i)))
          atTop (𝓝 0) ∧
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
          (Q_D i - avgSecond hl h₀ p P (μF i) (wSpec (2 ^ L.N i)) factoryRaw (slotFn i) (q0 i)))
          atTop (𝓝 0) ∧
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) * (A_D i - leadingOne hl p)) atTop (𝓝 0) ∧
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) * (Q_D i - leadingTwo hl p)) atTop (𝓝 (pinchNativeConst hl p)) ∧
        -- (c) Conditional posterior expansion, strictly where leadingOne hl p > 0
        (0 < leadingOne hl p →
          (∀ᶠ i in atTop, 0 < A_D i) ∧
          Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) * (Q_D i / A_D i - leadingTwo hl p / leadingOne hl p))
            atTop (𝓝 (pinchNativeConst hl p / leadingOne hl p)))) := by
  -- Single-witness unpack of M4B.4
  obtain ⟨ξ_b, v_star, hξ_cont, hξ_meas, hξ_hc, hξ_rad, hξb_lim, hdisp,
    hpref0, hpref1, h4cyc, ⟨M_ceil, hceil⟩, hspec, hwidth⟩ :=
    m4b4_selected_physical_root_return bey published hl h₀ hc L w l nc hm hvol hg td
  let s := physicalHeadSobolev
  let hs : 2 ≤ s := by decide
  let hSeq : ℕ → ℕ := fun i => ceilHead (2 ^ L.N i)
  let A_star := effAStar hl hs
  let G_star := effGStar hl hs
  let P := physicalSourcePoly lam b₀ hl w l nc
  let wSpec := fun D => torusSpectrum hl b₀ (wpProfile w l b₀) D
  let wField := fun D => legalFieldArg lam b₀ hl w l D
  let ξ_total : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i) := fun i X =>
    ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)
  let ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ :=
    fun i X => (ξ_total i X).toSub.val
  let q0 : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
      Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
    fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ_coeff i)
  let μE : ∀ i, Measure (EmitterState (2 ^ L.N i)) := fun i =>
    emitterLawLegal hl h₀ P
      (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
      (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i))
      (wSpec (2 ^ L.N i)) (wField (2 ^ L.N i)) (effJ0_pos hl c L i) (effJ_pos hl c L i) (q0 i)
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hN_ge1_all : ∀ i : ℕ, 1 ≤ L.N i := fun i => complexLab_N_ge_one L i
  have hPm : ∀ n, Measurable (Function.uncurry (P n)) := physicalSourcePoly_measurable lam b₀ hl w l nc
  have hPsymm : ∀ n x y, P n y x = P n x y := physicalSourcePoly_symm lam b₀ hl w l nc
  have hPg : PairGrowth (chamber lam) P := physicalSourcePoly_pairGrowth hl h₀ w l nc hm hvol hg
  have hw_meas : ∀ i, Measurable (wSpec (2 ^ L.N i)) :=
    fun i => displaced_measurable hl b₀ (drift_measurable hl _ (2 ^ L.N i))
  have hwField_meas : ∀ i, Measurable (wField (2 ^ L.N i)) :=
    fun i => legalFieldArg_measurable hl w l (2 ^ L.N i)
  have htail_clamp : ∀ i, ¬ tailChamberReady lam b₀ hl w l (2 ^ L.N i) →
      ∀ X k, wField (2 ^ L.N i) X k = clampInterval (bohrRawRadius lam) (wSpec (2 ^ L.N i) X k) :=
    fun i hnt X k => legalFieldArg_eq_clamp_of_not_tail hl w l hnt X k
  have htail_ev : ∀ᶠ i in atTop, tailChamberReady lam b₀ hl w l (2 ^ L.N i) ∧
      μE i = emitterLaw hl h₀ P
        (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
        (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i))
        (wSpec (2 ^ L.N i)) (effJ0_pos hl c L i) (effJ_pos hl c L i) (q0 i) := by
    filter_upwards [hD_top.eventually (tailChamberReady_eventually hl h₀ w l hm hvol hg)] with i ht
    exact ⟨ht, emitterLawLegal_eq_of_eq hl h₀ P _ _ (legalFieldArg_eq_of_tail hl w l ht) _ _ _⟩
  have hq0_meas : ∀ i, Measurable (q0 i) := fun i =>
    permChartMatrix_measurable hl (effJ0_pos hl c L i) (effJ_pos hl c L i) _ _ _ _ _ s (hSeq i) A_star G_star
      (ξ_coeff i) (hξ_meas i)
  have hL_nn : ∀ i, 0 ≤ physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)) :=
    fun i => physicalInterchangeRate_nonneg _ _
  have he := coeff_growth hl h₀ (wp_meas h₀ w l hm hg)
    (add_nonneg (packing_pos h₀).le (by norm_num : (0 : ℝ) ≤ 3)) (wp_price h₀ w l hvol hg)
  have hv := drift_small hl he
  obtain ⟨C_all, hCa, hwind_ev, _⟩ := wind_shiftField_anchor_bound bey hl h₀ hv
  obtain ⟨_, _, hscale_ev⟩ := pairAmpScale_bounds hl h₀ hPg
  obtain ⟨M_G, hMG, hG_bd⟩ := emitterGKernel_chamber_bound hl
  -- Set up M4C.2 trace-limit inputs on the single witness
  let r_s := chartFixedRadius A_star G_star
  let t_seq : ℕ → ℝ := fun i => min r_s (‖ξ_b i‖ + ((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)))
  have ht_nn : ∀ i, 0 ≤ t_seq i := fun i =>
    le_min (chartFixedRadius_pos _ _).le (add_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have ht_rad : ∀ i, t_seq i ≤ r_s := fun _ => min_le_left _ _
  have ht_bd : ∀ᶠ i in atTop, ∀ X : Fin (2 ^ L.N i) → ℝ, hsNorm s (ξ_coeff i X) ≤ t_seq i := by
    filter_upwards [hdisp (1 / 8 : ℝ) (by norm_num)] with i hi X
    refine le_min (hξ_rad i X) ?_
    change ‖ξ_total i X‖ ≤ _; have htri := norm_add_le (ξ_b i) (((2 ^ L.N i : ℕ) : ℝ)⁻¹ • augEval (lam := lam) X (v_star i))
    have hdi := hi X; simp only [add_sub_cancel_left] at hdi
    rw [show (-(7 / 8 : ℝ) + 1 / 8 : ℝ) = -(3 / 4 : ℝ) by norm_num] at hdi
    linarith only [htri, hdi]
  have ht_zero : Tendsto t_seq atTop (𝓝 0) :=
    squeeze_zero ht_nn (fun _ => min_le_right _ _)
      (by simpa [add_zero] using hξb_lim.add ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hDr_top))
  obtain ⟨S, hS⟩ := spatial_exists hl h₀
  let r_X : ℕ → ℝ := fun i => (2 * S + 1) * (1 + 2 * bohrRawRadius lam) * ((2 ^ L.N i : ℕ) : ℝ) ^ (-(7 / 12 : ℝ))
  have h2S : 0 ≤ 2 * S + 1 := by linarith only [hS.1]
  have ha_nn : 0 ≤ 1 + 2 * bohrRawRadius lam := by linarith only [radius_pos hl]
  have hrX_nn : ∀ i, 0 ≤ r_X i := fun i =>
    mul_nonneg (mul_nonneg h2S ha_nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hrX_zero : Tendsto r_X atTop (𝓝 0) := by
    simpa [r_X, mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 12)).comp hDr_top).const_mul _
  have hg_close : ∀ᶠ i in atTop, ∀ᵐ X ∂WallInverse.law lam (2 ^ L.N i),
      X ∉ bad hl (2 ^ L.N i) →
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹) * ∑ k : Fin (2 ^ L.N i),
          |wSpec (2 ^ L.N i) X k - classicalLocation hl k| ≤ r_X i := by
    filter_upwards [hD_top.eventually (eventually_gt_atTop 0),
      hD_top.eventually ((grain_tends S).eventually_le_const zero_lt_one),
      hD_top.eventually hv] with i hd0 hg1 hvi
    refine (WallInverse.inside lam (2 ^ L.N i)).mono fun X hX hnb => ?_
    have hcl := shift_close hl hd0 hS hvi.2 hg1 hX
    have hgd := good_distance hl hd0 hnb
    have hDpos : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := Nat.cast_pos.mpr hd0
    calc ((2 ^ L.N i : ℕ) : ℝ)⁻¹ * ∑ k, |wSpec (2 ^ L.N i) X k - classicalLocation hl k|
        ≤ ((2 ^ L.N i : ℕ) : ℝ)⁻¹ * ∑ _k : Fin (2 ^ L.N i), r_X i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
            (hcl k).trans ((mul_le_mul_of_nonneg_left hgd h2S).trans_eq (by dsimp [r_X]; rw [← mul_assoc]; norm_num))) (inv_nonneg.mpr hDpos.le)
      _ = r_X i := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hDpos.ne']
  have hbad_zero : Tendsto (fun i => (WallInverse.law lam (2 ^ L.N i) (bad hl (2 ^ L.N i))).toReal)
      atTop (𝓝 0) := by
    have hw_pos : 0 < (4 * wall lam) ^ 2 := sq_pos_of_pos (mul_pos (by norm_num) (wall_pos hl))
    have hf_zero : Tendsto (fun i => meanFee hl (2 ^ L.N i)) atTop (𝓝 0) := by
      have h1 := ((fee_decay hl bey).comp hD_top).mul (tendsto_inv_atTop_zero.comp hDr_top)
      rw [mul_zero] at h1
      refine h1.congr' (Eventually.of_forall fun i => ?_)
      have hDp : ((2 ^ L.N i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
      dsimp only [Function.comp_apply]; field_simp [hDp]
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
      (by simpa [zero_div] using hf_zero.div_const ((4 * wall lam) ^ 2))
    filter_upwards [hD_top.eventually (eventually_ge_atTop 2)] with i hD2
    haveI := WallInverse.probability hl hD2
    have hint := integral_mono ((integrable_const _).indicator (measurable_bad hl)) (fee_int hl hD2)
      (fun X => le_add_of_nonneg_left (sq_nonneg _))
    rw [integral_indicator (measurable_bad hl), setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hint
    exact (le_div_iff₀' hw_pos).mpr hint
  have hmemLp_all : ∀ i : ℕ, IsProbabilityMeasure (μE i) ∧
      MemLp (fun x : EmitterState (2 ^ L.N i) => x.2) 4 (μE i) := fun i =>
    ⟨emitterLawLegal_isProbability hl h₀ P hPm (hN_ge1_all i) (hL_nn i) _ _ _ (hw_meas i) (hwField_meas i)
        _ _ _ (hq0_meas i),
      emitterCoupling_memLp_four_legal hl h₀ P hPm hPg (hN_ge1_all i) (hL_nn i) _ _ _ (hw_meas i) (hwField_meas i)
        _ _ _ (hq0_meas i) (fun ω => (hceil i ω).2) (legalFieldArg_chamber_ae hl w l (2 ^ L.N i))⟩
  refine ⟨ξ_b, v_star, hξ_cont, hξ_meas, hξ_hc, hξ_rad, hpref0, hpref1, htail_clamp, htail_ev, h4cyc,
    ⟨M_ceil, hceil⟩, hspec, hmemLp_all,
    fun p hΦ hΩ h₁ h₂ => ?_⟩
  obtain ⟨M₁, hM₁, hb₁⟩ := contDiff_tag_chamber_bound hl p hΦ h₁
  obtain ⟨M₂, hM₂, hb₂⟩ := contDiff_tag_chamber_bound hl p hΦ h₂
  have htick_all : ∀ i : ℕ,
      let E_of (x : EmitterState (2 ^ L.N i)) := emitterEnergy p lam x.1
      let ρ_of (x : EmitterState (2 ^ L.N i)) := gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1
      let P1 (δ : ℝ) := ∫ x, tickOneWeight (E_of x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of x).matrix ∂μE i
      let P12 (δ : ℝ) := ∫ x, tickTwoWeight (E_of x) x.2 p.coupling p.Ω δ p.χ₁ p.χ₂ (ρ_of x).matrix ∂μE i
      let A_D := ∫ x, instOneRate (E_of x) x.2 p.coupling p.Ω p.χ₁ (ρ_of x).matrix ∂μE i
      let Q_D := ∫ x, instTwoRate (E_of x) x.2 p.coupling p.Ω p.χ₁ p.χ₂ (ρ_of x).matrix ∂μE i
      Tendsto (fun δ => P1 δ / δ) (𝓝[>] (0 : ℝ)) (𝓝 A_D) ∧
      Tendsto (fun δ => P12 δ / δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 Q_D) ∧
      (0 < A_D → (∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < P1 δ) ∧
        Tendsto (fun δ => (P12 δ / P1 δ) / δ) (𝓝[>] (0 : ℝ)) (𝓝 (Q_D / A_D))) ∧
      ((∀ t, p.χ₁ t ∈ Icc (0 : ℝ) 1) → (∀ t, p.χ₂ t ∈ Icc (0 : ℝ) 1) →
        ∀ fallback : ℝ, 0 < A_D →
          IsProbabilityMeasure (bohrBornPosterior (μE i)
            (fun x => instOneRate (E_of x) x.2 p.coupling p.Ω p.χ₁ (ρ_of x).matrix)) ∧
          (∫ x, (if instOneRate (E_of x) x.2 p.coupling p.Ω p.χ₁ (ρ_of x).matrix = 0 then fallback
            else instTwoRate (E_of x) x.2 p.coupling p.Ω p.χ₁ p.χ₂ (ρ_of x).matrix /
              instOneRate (E_of x) x.2 p.coupling p.Ω p.χ₁ (ρ_of x).matrix)
            ∂bohrBornPosterior (μE i)
              (fun x => instOneRate (E_of x) x.2 p.coupling p.Ω p.χ₁ (ρ_of x).matrix)) =
            Q_D / A_D ∧
          (∀ᶠ δ in 𝓝[>] (0 : ℝ),
            0 < P1 δ ∧
            IsProbabilityMeasure (bohrBornPosterior (μE i)
              (fun x => tickOneWeight (E_of x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of x).matrix)) ∧
            (∫ x, (if tickOneWeight (E_of x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of x).matrix = 0 then fallback
              else tickTwoWeight (E_of x) x.2 p.coupling p.Ω δ p.χ₁ p.χ₂ (ρ_of x).matrix /
                tickOneWeight (E_of x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of x).matrix)
              ∂bohrBornPosterior (μE i)
                (fun x => tickOneWeight (E_of x) x.2 p.coupling p.Ω δ p.χ₁ (ρ_of x).matrix)) =
              P12 δ / P1 δ)) := fun i => by
    obtain ⟨hprob, hO4⟩ := hmemLp_all i
    haveI := hprob
    have hNi : 1 ≤ L.N i := hN_ge1_all i
    have hD2 : 2 ≤ 2 ^ L.N i := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hNi)
    obtain ⟨R_i, hRi_pos, hRi_bd⟩ := torusSpectrum_fixed_dim_bound hl h₀ w l (Nat.two_pow_pos (L.N i))
    obtain ⟨M₁_i, hM₁_i, hb₁_i⟩ := contDiff_tag_radius_bound hl hRi_pos p hΦ h₁
    obtain ⟨M₂_i, hM₂_i, hb₂_i⟩ := contDiff_tag_radius_bound hl hRi_pos p hΦ h₂
    have hS_m : MeasurableSet {x : EmitterState (2 ^ L.N i) | ∀ k, |x.1 k| ≤ R_i} := by
      rw [show {x : EmitterState (2 ^ L.N i) | ∀ k, |x.1 k| ≤ R_i} =
          ⋂ k : Fin (2 ^ L.N i), {x : EmitterState (2 ^ L.N i) | |x.1 k| ≤ R_i} by ext x; simp]
      exact MeasurableSet.iInter fun k => measurableSet_le ((measurable_pi_apply k).comp measurable_fst).abs measurable_const
    have hspec_bd_ae : ∀ᵐ X ∂law lam (2 ^ L.N i), ∀ k, |wSpec (2 ^ L.N i) X k| ≤ R_i :=
      (WallInverse.inside lam (2 ^ L.N i)).mono fun X hX => hRi_bd X hX
    have hR_E : ∀ᵐ x ∂μE i, ∀ k, |x.1 k| ≤ R_i :=
      emitterLawLegal_ae_of_perm hl h₀ P hPm _ _ _ (hw_meas i) (hwField_meas i) _ _ _ (hq0_meas i) hS_m fun perm => by
        haveI := permSampleMeasure_isProbability hl hD2 (effJ0_pos hl c L i) (effJ_pos hl c L i) perm
        haveI : IsProbabilityMeasure (law lam (2 ^ L.N i)) := WallInverse.probability hl hD2
        haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin (effJ0 hl c L i) =>
            frameHaar (I := Fin (2 ^ L.N i / effJ0 hl c L i))) := Measure.pi.instIsProbabilityMeasure _
        haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot (2 ^ L.N i)
            (effJ0 hl c L i) (effJ hl c L i) (effJ0_pos hl c L i) (effJ_pos hl c L i) perm))) := by
          unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
        haveI : IsProbabilityMeasure (fieldMeasure (2 ^ L.N i)) := fieldMeasure_isProbability _
        exact Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hspec_bd_ae))
    have hgen := emitter_general_tag_tick_limits (μE i)
      (fun x => emitterEnergy p lam x.1) Prod.snd (fun x => gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1)
      p.coupling hΩ ((emitterEnergy_measurable p lam).comp measurable_fst) measurable_snd
      ((gibbsDensity_measurable p lam _).comp measurable_fst) hO4
      p.χ₁ p.χ₂ h₁.continuous.measurable h₂.continuous.measurable hM₁_i hM₂_i
      (hR_E.mono fun x hx a b _ => hb₁_i _ _ (hx a) (hx b))
      (hR_E.mono fun x hx a b _ => hb₂_i _ _ (hx a) (hx b))
    refine ⟨hgen.2.2.1, hgen.2.2.2.1, hgen.2.2.2.2, fun ht1 ht2 fallback hA0 => ?_⟩
    have hpr := emitter_prob_tag_tick_limits (μE i)
      (fun x => emitterEnergy p lam x.1) Prod.snd (fun x => gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1)
      p.coupling hΩ ((emitterEnergy_measurable p lam).comp measurable_fst) measurable_snd
      ((gibbsDensity_measurable p lam _).comp measurable_fst) hO4
      p.χ₁ p.χ₂ h₁.continuous.measurable h₂.continuous.measurable ht1 ht2
    exact ⟨(hpr.2.2.2.2.2.2 fallback hA0).1, (hpr.2.2.2.2.2.2 fallback hA0).2.1,
      (hpr.2.2.2.2.2.2 fallback hA0).2.2.1⟩
  let C_p := emitterConnConst lam b₀ hl h₀ p M₁ M₂ M_G M_ceil C_all
  have hC_nn : 0 ≤ C_p := emitterConnConst_nonneg lam b₀ hl h₀ p hM₁.le hM₂.le hMG.le hCa.le
  have hclose_ev : ∀ᶠ i in atTop,
      |(∫ x, instOneRate (emitterEnergy p lam x.1) x.2 p.coupling p.Ω p.χ₁
          (gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1).matrix ∂μE i) -
        avgFirst hl h₀ p P (effFactoryMeasure hl c L i) (wSpec (2 ^ L.N i)) factoryRaw
          (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)) (q0 i)| +
      |(∫ x, instTwoRate (emitterEnergy p lam x.1) x.2 p.coupling p.Ω p.χ₁ p.χ₂
          (gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1).matrix ∂μE i) -
        avgSecond hl h₀ p P (effFactoryMeasure hl c L i) (wSpec (2 ^ L.N i)) factoryRaw
          (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)) (q0 i)| ≤
      C_p * ((2 ^ L.N i : ℕ) : ℝ) * Real.exp (-((2 ^ L.N i : ℕ) : ℝ)) := by
    filter_upwards [htail_ev, hspec, hD_top.eventually hwind_ev, hD_top.eventually hscale_ev] with
      i ⟨_, hμ_eq⟩ hsi hwi hsci
    rw [hμ_eq]
    exact emitter_rates_close_to_avg hl h₀ P hPm hPsymm p hΦ hΩ
      h₁.continuous.measurable h₂.continuous.measurable hM₁ hM₂ hMG.le hCa.le hG_bd hb₁ hb₂
      (hN_ge1_all i) (hL_nn i) _ _ (hw_meas i) _ _ _ (hq0_meas i)
      (fun ω => (hceil i ω).2) hsi (fun X hord => (hwi X hord).2) (fun w' hw' p' q' => (hsci w' hw' p' q').1)
  have hdecay : Tendsto (fun i => C_p * (((2 ^ L.N i : ℕ) : ℝ) ^ 2 * Real.exp (-((2 ^ L.N i : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_sq_mul_exp_neg_atTop hD_top).const_mul C_p
  have hdiffA : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
      ((∫ x, instOneRate (emitterEnergy p lam x.1) x.2 p.coupling p.Ω p.χ₁
          (gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1).matrix ∂μE i) -
        avgFirst hl h₀ p P (effFactoryMeasure hl c L i) (wSpec (2 ^ L.N i)) factoryRaw
          (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)) (q0 i))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [hclose_ev] with i hi
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hi)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hdiffQ : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
      ((∫ x, instTwoRate (emitterEnergy p lam x.1) x.2 p.coupling p.Ω p.χ₁ p.χ₂
          (gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1).matrix ∂μE i) -
        avgSecond hl h₀ p P (effFactoryMeasure hl c L i) (wSpec (2 ^ L.N i)) factoryRaw
          (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)) (q0 i))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [hclose_ev] with i hi
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hi)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have htr := m4c2_avgTrace_tendsto_nativeConst published hl hc hs L hSeq
    (fun i => wSpec (2 ^ L.N i)) hw_meas (hspec.mono fun i hi => hi.mono fun X hX => hX.2)
    r_X hrX_nn hrX_zero hg_close hbad_zero ξ_coeff hξ_meas hξ_hc hξ_rad t_seq ht_nn ht_rad ht_bd ht_zero
    p hΦ hΩ h₁ h₂
  obtain ⟨hW1, hW2, _, _⟩ := hwidth p hΦ hΩ h₁ h₂
  have hAlim : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
      ((∫ x, instOneRate (emitterEnergy p lam x.1) x.2 p.coupling p.Ω p.χ₁
          (gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1).matrix ∂μE i) - leadingOne hl p))
      atTop (𝓝 0) := by
    have hadd := hdiffA.add hW1; rw [add_zero] at hadd
    exact hadd.congr fun i => by dsimp only; ring
  have hQlim : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
      ((∫ x, instTwoRate (emitterEnergy p lam x.1) x.2 p.coupling p.Ω p.χ₁ p.χ₂
          (gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1).matrix ∂μE i) - leadingTwo hl p))
      atTop (𝓝 (pinchNativeConst hl p)) := by
    have hQavg := (hdiffQ.add (hW2.add htr))
    rw [zero_add, zero_add] at hQavg
    exact hQavg.congr fun i => by
      have htr_eq : avgTrace p (effFactoryMeasure hl c L i) (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) lam
          factoryRaw (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i))
          (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) physicalHeadSobolev (ceilHead (2 ^ L.N i))
            (effAStar hl hs) (effGStar hl hs) fun X => (ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)).toSub.val) =
          avgTrace p (effFactoryMeasure hl c L i) (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) lam
          (fun w => w.1) (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i))
          (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (selectedMbar lam) (factoryHaarTol L.N i)
            (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i) physicalHeadSobolev (ceilHead (2 ^ L.N i))
            (effAStar hl hs) (effGStar hl hs) fun X => (ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)).toSub.val) := rfl
      dsimp only [s, hSeq, A_star, G_star, P, wSpec, ξ_total, ξ_coeff, q0]
      rw [htr_eq]; ring
  refine ⟨htick_all, htr, hdiffA, hdiffQ, hAlim, hQlim, fun hA0 => ?_⟩
  have hQsub : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
      ((∫ x, instTwoRate (emitterEnergy p lam x.1) x.2 p.coupling p.Ω p.χ₁ p.χ₂
          (gibbsDensity p lam (Nat.two_pow_pos (L.N i)) x.1).matrix ∂μE i) - leadingTwo hl p) -
      pinchNativeConst hl p) atTop (𝓝 0) := by
    have h := hQlim.sub (tendsto_const_nhds (x := pinchNativeConst hl p))
    rwa [_root_.sub_self] at h
  exact constant_quotient_limit hD_top hA0 hAlim hQsub tendsto_const_nhds

end SixBirdsBH.Replica.Gravitational.WallChart
