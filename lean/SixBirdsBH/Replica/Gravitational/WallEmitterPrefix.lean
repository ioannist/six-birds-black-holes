import SixBirdsBH.Replica.Gravitational.WallEmitterSource
import SixBirdsBH.Replica.Gravitational.WallEndpointIdentity

/-!
# Finite-Prefix Legal Field Convention and All-Dimension Fourth Moments

Establishes the deterministic finite-prefix legal field-argument convention for the
selected physical emitter ensemble without altering the scalar spectrum `wSpec`,
the Gibbs state, or the admitted uncut dimension tail:

1. `tailChamberReady` is the deterministic threshold predicate asserting that every
   ordered raw draw `X` maps under `torusSpectrum` into `[-chamber lam, chamber lam]`,
   and holds eventually (`tailChamberReady_eventually`).
2. `legalFieldArg` uses the uncut `torusSpectrum` on the deterministic tail and
   clamps field arguments to `[-bohrRawRadius lam, bohrRawRadius lam]` on the finite
   prefix, matching the parent legal field-argument convention while keeping the
   scalar spectrum `wSpec` unchanged across all dimensions.
3. For every fixed dimension `D = 2 ^ d` (`d ≥ 1`), proves finite fixed-dimension
   bounds on `torusSpectrum`, `wind`, and `pairAmpScale` (with no uniformity required),
   and derives `IsProbabilityMeasure` and `MemLp O 4` for `emitterLawLegal` at every
   fixed dimension `d ≥ 1`. On `tailChamberReady`, `emitterLawLegal` coincides
   identically with `emitterLaw`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

private local instance instMeasurableSpaceMatrixComplex_emitterPrefix {I : Type*} :
    MeasurableSpace (Matrix I I ℂ) := borel _
private local instance instBorelSpaceMatrixComplex_emitterPrefix {I : Type*} :
    BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
private local instance instCompactSpaceUnitaryGroup_emitterPrefix {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
private local instance instIsProbFrameHaar_emitterPrefix {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
private local instance instMeasurableSpacePerm_emitterPrefix {D : ℕ} :
    MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
private local instance instMeasurableSingletonPerm_emitterPrefix {D : ℕ} :
    MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩

/-! ### Section 1: Deterministic Finite-Prefix Legal Field Convention -/

section PrefixFieldConvention

/-- Deterministic tail threshold: `0 < D` and every ordered draw `X` has uncut
`torusSpectrum` inside the native chamber `[-chamber lam, chamber lam]`. -/
def tailChamberReady (lam b₀ : ℝ) (hl : 0 < lam) {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N)
    (l : N → ℕ → ℝ) (D : ℕ) : Prop :=
  0 < D ∧ ∀ X : Fin D → ℝ, order lam X →
    ∀ k : Fin D, |torusSpectrum hl b₀ (wpProfile w l b₀) D X k| ≤ chamber lam

/-- The deterministic tail threshold `tailChamberReady` holds for all sufficiently large `D`. -/
theorem tailChamberReady_eventually {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (hm : Measurable l) (hvol : ∀ len, b₀ ≤ len → w len univ = ENNReal.ofReal (wpVolume len))
    (hg : ∀ len, b₀ ≤ len → ∀ᵐ X ∂w len, (∀ j, b₀ ≤ l X j) → marked b₀ len (l X)) :
    ∀ᶠ D : ℕ in atTop, tailChamberReady lam b₀ hl w l D := by
  have he := coeff_growth hl h₀ (wp_meas h₀ w l hm hg)
    (add_nonneg (packing_pos h₀).le (by norm_num : (0 : ℝ) ≤ 3)) (wp_price h₀ w l hvol hg)
  have hv := drift_small hl he
  obtain ⟨S, hS⟩ := spatial_exists hl h₀
  filter_upwards [eventually_gt_atTop (0 : ℕ), grain_fits S (chamber_large hl), hv] with D hD hgD huD
  exact ⟨hD, fun X hX => shift_inside hD hS huD.2 hgD.1 hX hgD.2⟩

/-- Parent legal field-argument map: uncut `torusSpectrum` on the deterministic chamber-ready
tail, and `clampInterval (bohrRawRadius lam)` on the finite prefix. -/
def legalFieldArg (lam b₀ : ℝ) (hl : 0 < lam) {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N)
    (l : N → ℕ → ℝ) (D : ℕ) (X : Fin D → ℝ) : Fin D → ℝ :=
  if tailChamberReady lam b₀ hl w l D then
    torusSpectrum hl b₀ (wpProfile w l b₀) D X
  else
    fun k => clampInterval (bohrRawRadius lam) (torusSpectrum hl b₀ (wpProfile w l b₀) D X k)

theorem legalFieldArg_eq_of_tail {lam b₀ : ℝ} (hl : 0 < lam) {N : Type*} [MeasurableSpace N]
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) {D : ℕ} (h : tailChamberReady lam b₀ hl w l D) :
    legalFieldArg lam b₀ hl w l D = torusSpectrum hl b₀ (wpProfile w l b₀) D := by
  funext X; unfold legalFieldArg; exact if_pos h

theorem legalFieldArg_eq_clamp_of_not_tail {lam b₀ : ℝ} (hl : 0 < lam) {N : Type*} [MeasurableSpace N]
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) {D : ℕ} (h : ¬ tailChamberReady lam b₀ hl w l D)
    (X : Fin D → ℝ) (k : Fin D) :
    legalFieldArg lam b₀ hl w l D X k =
      clampInterval (bohrRawRadius lam) (torusSpectrum hl b₀ (wpProfile w l b₀) D X k) := by
  unfold legalFieldArg; rw [if_neg h]

private theorem clampInterval_continuous (r : ℝ) : Continuous (clampInterval r) := by
  unfold clampInterval
  exact continuous_const.max (continuous_const.min continuous_id)

theorem legalFieldArg_measurable {lam b₀ : ℝ} (hl : 0 < lam) {N : Type*} [MeasurableSpace N]
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (D : ℕ) :
    Measurable (legalFieldArg lam b₀ hl w l D) := by
  have hw : Measurable (torusSpectrum hl b₀ (wpProfile w l b₀) D) :=
    displaced_measurable hl b₀ (drift_measurable hl _ D)
  by_cases h : tailChamberReady lam b₀ hl w l D
  · rwa [legalFieldArg_eq_of_tail hl w l h]
  · have hEq : legalFieldArg lam b₀ hl w l D =
        fun X k => clampInterval (bohrRawRadius lam) (torusSpectrum hl b₀ (wpProfile w l b₀) D X k) := by
      funext X k; exact legalFieldArg_eq_clamp_of_not_tail hl w l h X k
    rw [hEq]
    exact measurable_pi_lambda _ fun k =>
      (clampInterval_continuous (bohrRawRadius lam)).measurable.comp ((measurable_pi_apply k).comp hw)

/-- At every fixed dimension `D`, the legal field arguments lie inside `[-chamber lam, chamber lam]`
almost surely under `law lam D`. -/
theorem legalFieldArg_chamber_ae {lam b₀ : ℝ} (hl : 0 < lam) {N : Type*} [MeasurableSpace N]
    (w : Kernel ℝ N) (l : N → ℕ → ℝ) (D : ℕ) :
    ∀ᵐ X ∂law lam D, ∀ k : Fin D, |legalFieldArg lam b₀ hl w l D X k| ≤ chamber lam := by
  by_cases h : tailChamberReady lam b₀ hl w l D
  · rw [legalFieldArg_eq_of_tail hl w l h]
    exact (WallInverse.inside lam D).mono fun X hX => h.2 X hX
  · refine ae_of_all _ fun X k => ?_
    rw [legalFieldArg_eq_clamp_of_not_tail hl w l h X k]
    have hmem := clampInterval_mem (radius_pos hl).le (torusSpectrum hl b₀ (wpProfile w l b₀) D X k)
    exact (abs_le.mpr hmem).trans (bohrRawRadius_lt_chamber hl).le

/-- Fixed-dimension deterministic bound on the unchanged scalar spectrum `torusSpectrum` on
ordered configurations `order lam X`, valid for every `D > 0`. -/
theorem torusSpectrum_fixed_dim_bound {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ) {D : ℕ} (hD : 0 < D) :
    ∃ R_D : ℝ, 0 < R_D ∧ ∀ X : Fin D → ℝ, order lam X →
      ∀ k : Fin D, |torusSpectrum hl b₀ (wpProfile w l b₀) D X k| ≤ R_D := by
  obtain ⟨S, hS⟩ := spatial_exists hl h₀
  obtain ⟨R, C₀, _, _, hr, hC₀, _, _, _, hφ⟩ := bohr_ward_native_envelopes hl
  let P_c := torusCoeff hl b₀ (wpProfile w l b₀)
  let M_drift : ℝ := ∑ m ∈ Finset.range (slowHead D), |P_c m| * (C₀ * Real.exp (lam / 2 * (m + 1 : ℝ)))
  have hMd_nn : 0 ≤ M_drift := Finset.sum_nonneg fun m _ => by positivity
  let R_D : ℝ := wall lam + grain D S + ((D : ℝ)⁻¹) ^ 2 * M_drift
  have hRD_pos : 0 < R_D := by
    have hw : 0 < wall lam := wall_pos hl
    have hg : 0 ≤ grain D S := grain_nn hS.1 D
    positivity
  refine ⟨R_D, hRD_pos, fun X hX k => ?_⟩
  unfold torusSpectrum displaced
  have hXk : |X k| ≤ wall lam := hX k
  have hsh : |shiftField lam b₀ X (X k)| ≤ grain D S := (hS.2 D hD X).1 (X k) hXk
  have hmem : X k ∈ Ioo (-R) R := abs_lt.mp (hXk.trans_lt hr)
  have hdr : |torusDrift lam P_c D (X k)| ≤ M_drift := by
    unfold torusDrift
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ m (X k) hmem).2.1 (abs_nonneg _)
  have h1 := abs_add_le (X k + shiftField lam b₀ X (X k)) (((D : ℝ)⁻¹) ^ 2 * torusDrift lam P_c D (X k))
  have h2 := abs_add_le (X k) (shiftField lam b₀ X (X k))
  rw [abs_mul, abs_of_nonneg (sq_nonneg ((D : ℝ)⁻¹))] at h1
  have h3 : ((D : ℝ)⁻¹) ^ 2 * |torusDrift lam P_c D (X k)| ≤ ((D : ℝ)⁻¹) ^ 2 * M_drift :=
    mul_le_mul_of_nonneg_left hdr (sq_nonneg _)
  linarith only [h1, h2, hXk, hsh, h3]

end PrefixFieldConvention

/-! ### Section 2: Fixed-Dimension Winding and Pair-Scale Bounds -/

section FixedDimBounds

/-- Fixed-dimension deterministic bound on `wind lam (sourceImage lam b₀)` over the chamber box,
valid for every `D > 0` and every `X` without uniformity. -/
theorem wind_fixed_dim_bound {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) {D : ℕ} :
    ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ (X : Fin D → ℝ) (x y : ℝ),
      |x| ≤ chamber lam → |y| ≤ chamber lam →
      |wind lam (sourceImage lam b₀) X x y| ≤ C_D := by
  obtain ⟨P_w, hPw⟩ := native_winding_control hl h₀
  refine ⟨grain D (windPrice lam P_w), ?_, fun X x y hx hy => ?_⟩
  · exact (hPw.spatial hl (fun _ : Fin D => (0 : ℝ))).nn
  · rw [← winding_eq_source hl b₀ X hx hy]
    exact (hPw.spatial hl X).size x hx y hy

/-- Fixed-dimension deterministic bound on `pairAmpScale` over the chamber box,
valid for every `D ≥ 1` without uniformity. -/
theorem pairAmpScale_fixed_dim_bound {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    {P : ℕ → ℝ → ℝ → ℝ} (hPg : PairGrowth (chamber lam) P) {D : ℕ} (hD : 1 ≤ D) :
    ∃ B_D : ℝ, 0 < B_D ∧ ∀ (w : Fin D → ℝ), (∀ p, |w p| ≤ chamber lam) →
      ∀ p q : Fin D, |pairAmpScale hl h₀ P w p q| ≤ B_D := by
  obtain ⟨K, hK, hPK⟩ := hPg
  let B_D : ℝ := Real.exp (Real.exp (K * (pairHead D + 1 : ℝ)) / (2 * (D : ℝ) ^ 2))
  refine ⟨B_D, Real.exp_pos _, fun w hw p q => ?_⟩
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  unfold pairAmpScale
  have hvar_nn : 0 ≤ (sampleVariance hl h₀ (nativeLocations w) (p, q) : ℝ) / (D : ℝ) ^ 2 := by
    positivity
  have hsq_ge1 : 1 ≤ Real.sqrt (1 + (sampleVariance hl h₀ (nativeLocations w) (p, q) : ℝ) / (D : ℝ) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith only [hvar_nn])
  have hinv_le1 : (Real.sqrt (1 + (sampleVariance hl h₀ (nativeLocations w) (p, q) : ℝ) / (D : ℝ) ^ 2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hsq_ge1
  have hnn : 0 ≤ Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) *
      (Real.sqrt (1 + (sampleVariance hl h₀ (nativeLocations w) (p, q) : ℝ) / (D : ℝ) ^ 2))⁻¹ := by
    positivity
  rw [abs_of_nonneg hnn]
  have hP_le : P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2) ≤
      Real.exp (K * (pairHead D + 1 : ℝ)) / (2 * (D : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans (hPK _ _ (hw p) _ (hw q))) (by positivity)
  have hexp_le : Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) ≤ B_D :=
    Real.exp_le_exp.mpr hP_le
  calc Real.exp (P (pairHead D) (w p) (w q) / (2 * (D : ℝ) ^ 2)) *
        (Real.sqrt (1 + (sampleVariance hl h₀ (nativeLocations w) (p, q) : ℝ) / (D : ℝ) ^ 2))⁻¹
      ≤ B_D * 1 := mul_le_mul hexp_le hinv_le1 (by positivity) (Real.exp_pos _).le
    _ = B_D := mul_one B_D

end FixedDimBounds

/-! ### Section 3: All-Dimension Legal Physical Emitter Law and `MemLp O 4` -/

section LegalEmitterLawAndMemLp

/-- Pushforward map from a fixed-permutation fibre to `EmitterState (2 ^ d)` keeping the
unchanged scalar spectrum `wSpec` in the first component and evaluating the coupling at the
legal field arguments `wField`. -/
def permToEmitterLegal {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {d J₀ J : ℕ} (wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d)))
    (s : PermSample (2 ^ d) J₀ J hJ₀ hJ perm) : EmitterState (2 ^ d) :=
  (wSpec s.1.1.1,
    emitterCoupling hl h₀ P (Nat.two_pow_pos d) (jointSlot (2 ^ d) J₀ J hJ₀ hJ perm)
      s.1.1.1 (wField s.1.1.1) s.1.2 s.2 (q0 (s.1.1.1, s.1.1.2, perm)))

theorem permToEmitterLegal_snd_eq {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {d J₀ J : ℕ} (wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d))) (s : PermSample (2 ^ d) J₀ J hJ₀ hJ perm) :
    (permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm s).2 =
      (permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 := rfl

theorem permToEmitterLegal_eq_of_eq {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {d J₀ J : ℕ} {wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ} (heq : wField = wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (perm : Equiv.Perm (Fin (2 ^ d))) :
    permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm =
      permToEmitter hl h₀ P wSpec hJ₀ hJ q0 perm := by
  subst heq; rfl

theorem permToEmitterLegal_measurable {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} (wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hwSpec : Measurable wSpec) (hwField : Measurable wField)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    (perm : Equiv.Perm (Fin (2 ^ d))) :
    Measurable (permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm) :=
  (hwSpec.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
    (measurable_snd.comp (permToEmitter_measurable hl h₀ P hP wField hwField hJ₀ hJ q0 hq0 perm))

/-- Exact physical joint law on `EmitterState (2 ^ d)` using the unchanged scalar spectrum
`wSpec` and the legal field arguments `wField`. Coincides identically with `emitterLaw`
whenever `wField = wSpec`. -/
def emitterLawLegal {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {d J₀ J : ℕ} (L_rate : ℝ) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    Measure (EmitterState (2 ^ d)) :=
  Measure.sum fun perm : Equiv.Perm (Fin (2 ^ d)) =>
    ENNReal.ofReal (interchangeProb L_rate r perm) •
      (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm).map
        (permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm)

theorem emitterLawLegal_eq_of_eq {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (P : ℕ → ℝ → ℝ → ℝ)
    {d J₀ J : ℕ} (L_rate : ℝ) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    {wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ} (heq : wField = wSpec)
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) :
    emitterLawLegal hl h₀ P L_rate r wSpec wField hJ₀ hJ q0 =
      emitterLaw hl h₀ P L_rate r wSpec hJ₀ hJ q0 := by
  subst heq; rfl

theorem emitterLawLegal_isProbability {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} (hd : 1 ≤ d) {L_rate : ℝ} (hL : 0 ≤ L_rate) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hwSpec : Measurable wSpec) (hwField : Measurable wField)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0) :
    IsProbabilityMeasure (emitterLawLegal hl h₀ P L_rate r wSpec wField hJ₀ hJ q0) := by
  have hD2 : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  refine ⟨?_⟩
  rw [emitterLawLegal, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hterm : ∀ perm : Equiv.Perm (Fin (2 ^ d)),
      (ENNReal.ofReal (interchangeProb L_rate r perm) •
        (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm).map
          (permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm)) Set.univ =
        ENNReal.ofReal (interchangeProb L_rate r perm) := fun perm => by
    haveI := permSampleMeasure_isProbability hl hD2 hJ₀ hJ perm
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (permToEmitterLegal_measurable hl h₀ P hP wSpec wField hwSpec hwField hJ₀ hJ q0 hq0 perm)
        MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun perm _ => interchangeProb_nonneg hL r perm),
    interchangeProb_sum hL r, ENNReal.ofReal_one]

theorem integrable_and_integral_emitterLawLegal {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} {L_rate : ℝ} (hL : 0 ≤ L_rate) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hwSpec : Measurable wSpec) (hwField : Measurable wField)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {f : EmitterState (2 ^ d) → ℝ} (hf_meas : Measurable f)
    (hf_int : ∀ perm : Equiv.Perm (Fin (2 ^ d)),
      Integrable (fun s => f (permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm s))
        (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm)) :
    Integrable f (emitterLawLegal hl h₀ P L_rate r wSpec wField hJ₀ hJ q0) ∧
    (∫ x, f x ∂emitterLawLegal hl h₀ P L_rate r wSpec wField hJ₀ hJ q0) =
      ∑ perm : Equiv.Perm (Fin (2 ^ d)), interchangeProb L_rate r perm *
        ∫ s, f (permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm s)
          ∂permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm := by
  let μp (perm : Equiv.Perm (Fin (2 ^ d))) : Measure (EmitterState (2 ^ d)) :=
    ENNReal.ofReal (interchangeProb L_rate r perm) •
      (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm).map
        (permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm)
  have hmi : ∀ perm, Integrable f (μp perm) := fun perm => by
    have hm := permToEmitterLegal_measurable hl h₀ P hP wSpec wField hwSpec hwField hJ₀ hJ q0 hq0 perm
    exact ((integrable_map_measure hf_meas.aestronglyMeasurable hm.aemeasurable).mpr
      (hf_int perm)).smul_measure ENNReal.ofReal_ne_top
  have hsum_eq : emitterLawLegal hl h₀ P L_rate r wSpec wField hJ₀ hJ q0 = ∑ perm, μp perm :=
    Measure.sum_fintype μp
  rw [hsum_eq]
  refine ⟨integrable_finset_sum_measure.mpr fun perm _ => hmi perm, ?_⟩
  rw [integral_finset_sum_measure (fun perm _ => hmi perm)]
  refine Finset.sum_congr rfl fun perm _ => ?_
  have hm := permToEmitterLegal_measurable hl h₀ P hP wSpec wField hwSpec hwField hJ₀ hJ q0 hq0 perm
  rw [integral_smul_measure, ENNReal.toReal_ofReal (interchangeProb_nonneg hL r perm),
    smul_eq_mul, integral_map hm.aemeasurable hf_meas.aestronglyMeasurable]

theorem emitterLawLegal_ae_of_perm {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} {L_rate : ℝ} (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hwSpec : Measurable wSpec) (hwField : Measurable wField)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {S : Set (EmitterState (2 ^ d))} (hS : MeasurableSet S)
    (hae : ∀ perm : Equiv.Perm (Fin (2 ^ d)),
      ∀ᵐ s ∂permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm,
        permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm s ∈ S) :
    ∀ᵐ x ∂emitterLawLegal hl h₀ P L_rate r wSpec wField hJ₀ hJ q0, x ∈ S := by
  rw [ae_iff, emitterLawLegal]
  change (Measure.sum _) Sᶜ = 0
  rw [Measure.sum_apply _ hS.compl]
  refine ENNReal.tsum_eq_zero.mpr fun perm => ?_
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (permToEmitterLegal_measurable hl h₀ P hP wSpec wField hwSpec hwField hJ₀ hJ q0 hq0 perm)
      hS.compl]
  have h0 := ae_iff.mp (hae perm)
  rw [show permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm ⁻¹' Sᶜ =
      {s | ¬ permToEmitterLegal hl h₀ P wSpec wField hJ₀ hJ q0 perm s ∈ S} from rfl, h0, mul_zero]

/-- Parameterized pointwise-in-`(X, U₀, V)` fourth-moment bound on `pairAmp` for any finite
scale ceiling `B_D ≥ 0` and winding ceiling `C_D ≥ 0`. -/
theorem pairAmp_fourth_moment_bound_of_scale {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) {D : ℕ} (hD : 1 ≤ D) (X w : Fin D → ℝ) (p q : Fin D)
    {C_D B_D : ℝ} (hCD : 0 ≤ C_D) (hBD : 0 ≤ B_D)
    (hwind : |wind lam (sourceImage lam b₀) X (w p) (w q)| ≤ C_D)
    (hscale : |pairAmpScale hl h₀ P w p q| ≤ B_D) :
    let K := 8 * (B_D * (1 + C_D)) ^ 4 + 24 * B_D ^ 4 * varianceBill hl b₀ ^ 2
    Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair p q| ^ 2) (SoftClock.iid (Fin D × Fin D)) ∧
    Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair p q| ^ 4) (SoftClock.iid (Fin D × Fin D)) ∧
    (∫ Z_pair, |pairAmp hl h₀ P X w Z_pair p q| ^ 4 ∂SoftClock.iid (Fin D × Fin D)) ≤ K := by
  dsimp only
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D × Fin D)) := by unfold SoftClock.iid; infer_instance
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDinv : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDge1
  have hdet : |pairAmpDet hl h₀ P X w p q| ≤ B_D * (1 + C_D) := by
    unfold pairAmpDet; rw [abs_mul]
    exact mul_le_mul hscale ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [hwind]))
      (abs_nonneg _) hBD
  have hpw : ∀ Z_pair, |pairAmp hl h₀ P X w Z_pair p q| ≤
      B_D * (1 + C_D) + B_D * |sampleField hl h₀ (nativeLocations w) Z_pair (p, q)| := fun Z_pair => by
    rw [pairAmp_eq_det_add]
    refine (abs_add_le _ _).trans (add_le_add hdet ?_)
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hDnn)]
    have hcoeff : |pairAmpScale hl h₀ P w p q| * (D : ℝ)⁻¹ ≤ B_D :=
      (mul_le_mul hscale hDinv (inv_nonneg.mpr hDnn) hBD).trans_eq (mul_one B_D)
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  have hm_pa : Measurable (fun Z_pair => pairAmp hl h₀ P X w Z_pair p q) := by
    unfold pairAmp sampleField
    refine measurable_const.mul (measurable_const.add (Measurable.div_const ?_ _))
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  obtain ⟨_, hi4, _, hmom4⟩ := draw_moments_le (sampleVector hl h₀ (nativeLocations w)) (p, q)
    (show ‖sampleVector hl h₀ (nativeLocations w) (p, q)‖ ^ 2 ≤ varianceBill hl b₀ from
      transfer_sq hl h₀ (w p) (w q))
  have hpow4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b ha hb => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]
  have hmaj4 : Integrable (fun Z_pair => 8 * (B_D * (1 + C_D)) ^ 4 +
      (8 * B_D ^ 4) * sampleField hl h₀ (nativeLocations w) Z_pair (p, q) ^ 4)
      (SoftClock.iid (Fin D × Fin D)) :=
    (integrable_const _).add (hi4.const_mul (8 * B_D ^ 4))
  have hpa4_le : ∀ Z_pair, ‖|pairAmp hl h₀ P X w Z_pair p q| ^ 4‖ ≤
      8 * (B_D * (1 + C_D)) ^ 4 +
        (8 * B_D ^ 4) * sampleField hl h₀ (nativeLocations w) Z_pair (p, q) ^ 4 := fun Z_pair => by
    rw [Real.norm_of_nonneg (by positivity)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hpw Z_pair) 4).trans ?_
    refine (hpow4 _ _ (by positivity) (by positivity)).trans ?_
    have hsf4 : |sampleField hl h₀ (nativeLocations w) Z_pair (p, q)| ^ 4 =
        sampleField hl h₀ (nativeLocations w) Z_pair (p, q) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [mul_pow B_D |sampleField hl h₀ (nativeLocations w) Z_pair (p, q)| 4, hsf4]
    linarith
  have hint4 : Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair p q| ^ 4)
      (SoftClock.iid (Fin D × Fin D)) :=
    hmaj4.mono' (hm_pa.abs.pow_const 4).aestronglyMeasurable (ae_of_all _ hpa4_le)
  have hint2 : Integrable (fun Z_pair => |pairAmp hl h₀ P X w Z_pair p q| ^ 2)
      (SoftClock.iid (Fin D × Fin D)) := by
    refine ((integrable_const 1).add hint4).mono' (hm_pa.abs.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Z_pair => ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (|pairAmp hl h₀ P X w Z_pair p q| ^ 2 - 1)]
  refine ⟨hint2, hint4, ?_⟩
  refine (integral_mono hint4 hmaj4 fun z => by
    have := hpa4_le z; rwa [Real.norm_of_nonneg (by positivity)] at this).trans ?_
  have hi4' : Integrable (fun z => (8 * B_D ^ 4) * sampleField hl h₀ (nativeLocations w) z (p, q) ^ 4)
      (SoftClock.iid (Fin D × Fin D)) := hi4.const_mul (8 * B_D ^ 4)
  rw [integral_add (integrable_const _) hi4', integral_const, probReal_univ, one_smul, integral_const_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hmom4 (by positivity)).trans_eq (by ring))

/-- Fixed-dimension `Integrable ‖O‖⁴` on each permutation fibre for arbitrary finite scale
and winding ceilings `B_D, C_D ≥ 0`. -/
theorem permSample_coupling_norm_pow_four_integrable_of_scale {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    {d J₀ J : ℕ} (hd : 1 ≤ d)
    (wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ) (hwField : Measurable wField)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {M_ceil C_D B_D : ℝ} (hCD : 0 ≤ C_D) (hBD : 0 ≤ B_D)
    (hceil : ∀ ω, Joint.Core (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ ω.2.2) (q0 ω)) ((2 ^ d : ℕ) : ℝ) M_ceil)
    (hch : ∀ᵐ X ∂law lam (2 ^ d), ∀ k, |wField X k| ≤ chamber lam)
    (hwind : ∀ (X : Fin (2 ^ d) → ℝ), order lam X → ∀ x y, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |wind lam (sourceImage lam b₀) X x y| ≤ C_D)
    (hscale : ∀ w : Fin (2 ^ d) → ℝ, (∀ p, |w p| ≤ chamber lam) →
      ∀ p q, |pairAmpScale hl h₀ P w p q| ≤ B_D)
    (perm : Equiv.Perm (Fin (2 ^ d))) :
    Integrable (fun s => ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2‖ ^ 4)
      (permSampleMeasure lam (2 ^ d) J₀ J hJ₀ hJ perm) := by
  have hDpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hD1 : 1 ≤ 2 ^ d := hDpos
  have hD2 : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  obtain ⟨M_G, hMG, hG_bd⟩ := emitterGKernel_chamber_bound hl
  obtain ⟨c_d, hcd, hcd_fl⟩ := diagCellMass_floor hl
  set sc := |selectedBohrCouplingScale (canonicalHeatQ lam)|
  let D := 2 ^ d
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hpow4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := fun a b ha hb => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]
  haveI : IsProbabilityMeasure (law lam D) := WallInverse.probability hl hD2
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (Joint.joint (FibreOf (jointSlot D J₀ J hJ₀ hJ perm))) := by
    unfold Joint.joint; exact Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D × Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure (SoftClock.iid (Fin D)) := by unfold SoftClock.iid; infer_instance
  haveI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  haveI : IsProbabilityMeasure (fieldMeasure D) := fieldMeasure_isProbability D
  haveI : IsProbabilityMeasure (permSampleMeasure lam D J₀ J hJ₀ hJ perm) :=
    permSampleMeasure_isProbability hl hD2 hJ₀ hJ perm
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  let W := PermSample D J₀ J hJ₀ hJ perm
  let μW := permSampleMeasure lam D J₀ J hJ₀ hJ perm
  have hm_f : Measurable (fun s : W => ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2‖ ^ 4) :=
    (measurable_snd.norm.pow_const 4).comp (permToEmitter_measurable hl h₀ P hP wField hwField hJ₀ hJ q0 hq0 perm)
  have hO_ent_int : ∀ p q : Fin D,
      Integrable (fun s : W => ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 p q‖ ^ 4) μW := by
    intro p q
    have hme : Measurable (fun s : W => ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 p q‖ ^ 4) := by
      have hc : Continuous (fun M : Matrix (Fin D) (Fin D) ℂ => ‖M p q‖ ^ 4) :=
        ((continuous_id : Continuous (id : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ)).matrix_elem p q).norm.pow 4
      exact hc.measurable.comp (measurable_snd.comp (permToEmitter_measurable hl h₀ P hP wField hwField hJ₀ hJ q0 hq0 perm))
    by_cases hpq : p = q
    · subst hpq
      let K_d := (sc * M_G / Real.sqrt c_d) ^ 4
      have hZ_int : Integrable (fun s : W => K_d *
          SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p ^ 4) μW := by
        obtain ⟨_, hi4, _, _⟩ := draw_moments_le (SoftClock.diagonalVector hl h₀ hDpos) p
          (SoftClock.diagonal_le hl h₀ hDpos p)
        have h1 : Integrable (fun y : (Fin D → ℝ) × ℝ =>
            SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) y.1 p ^ 4)
            ((SoftClock.iid (Fin D)).prod softBohrUniform) := hi4.comp_fst softBohrUniform
        have h2 : Integrable (fun fld : FieldSpace D =>
            SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) fld.2.1 p ^ 4) (fieldMeasure D) :=
          h1.comp_snd (SoftClock.iid (Fin D × Fin D))
        exact (h2.comp_snd _).const_mul K_d
      refine hZ_int.mono' hme.aestronglyMeasurable ?_
      have hch_W : ∀ᵐ s : W ∂μW, ∀ k, |wField s.1.1.1 k| ≤ chamber lam :=
        Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hch))
      refine hch_W.mono fun s hs => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      unfold permToEmitter emitterCoupling selectedBohrCoupling fullPhysMat fullPhysLin fullPhysConst
        offDiagMat fullDiagMat
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_apply_eq, ↓reduceIte,
        mul_zero, zero_add, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
      have hG_le : |nativeGKernel lam (wField s.1.1.1 p) (wField s.1.1.1 p)| ≤ M_G := by
        rw [abs_of_nonneg (hG_bd _ _ (hs p) (hs p)).1]; exact (hG_bd _ _ (hs p) (hs p)).2
      have hden : Real.sqrt c_d ≤ |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)| := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (by nlinarith [hcd_fl hDpos p])
      have hsc_le : sc * |nativeGKernel lam (wField s.1.1.1 p) (wField s.1.1.1 p)| *
          (|SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| /
            |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)|) ≤
          (sc * M_G / Real.sqrt c_d) * |SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| := by
        have hd1 : |SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| /
            |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)| ≤
            |SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| / Real.sqrt c_d :=
          div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hcd) hden
        calc sc * |nativeGKernel lam (wField s.1.1.1 p) (wField s.1.1.1 p)| *
              (|SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| /
                |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)|)
            ≤ sc * M_G * (|SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| / Real.sqrt c_d) := by
              gcongr
          _ = _ := by ring
      rw [← mul_assoc]
      calc (sc * |nativeGKernel lam (wField s.1.1.1 p) (wField s.1.1.1 p)| *
              (|SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p| /
                |Real.sqrt ((D : ℝ) * diagCellMass hl hDpos p)|)) ^ 4 ≤
            ((sc * M_G / Real.sqrt c_d) *
              |SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p|) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hsc_le 4
        _ = K_d * SoftClock.draw (SoftClock.diagonalVector hl h₀ hDpos) s.2.2.1 p ^ 4 := by
            rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]; dsimp only [K_d]; ring
    · refine ⟨hme.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral μW permSampleMeasure
      rw [lintegral_prod _ hme.enorm.aemeasurable]
      let A := sc * M_G * Real.sqrt M_ceil
      let C_conn := 2 * sc
      let C_pa4 := 8 * (B_D * (1 + C_D)) ^ 4 + 24 * B_D ^ 4 * varianceBill hl b₀ ^ 2
      let B_tot := 8 * A ^ 4 * C_pa4 + 8 * C_conn ^ 4
      have hX_good : ∀ᵐ X ∂law lam D, order lam X ∧ ∀ k, |wField X k| ≤ chamber lam :=
        (WallInverse.inside lam D).and hch
      let μBase := ((law lam D).prod (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀)))).prod
        (Joint.joint (FibreOf sl))
      have hbase_good : ∀ᵐ y ∂μBase, order lam y.1.1 ∧ ∀ k, |wField y.1.1 k| ≤ chamber lam :=
        Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hX_good)
      have hζ_ae : ∀ᵐ fld ∂fieldMeasure D, fld.2.2 ∈ Icc (1 : ℝ) 2 :=
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem measurableSet_Icc))
      have hinner : ∀ᵐ y ∂μBase,
          (∫⁻ fld, ‖‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm (y, fld)).2 p q‖ ^ 4‖ₑ ∂fieldMeasure D) ≤
            ENNReal.ofReal B_tot := by
        refine hbase_good.mono fun y ⟨hord, hwy⟩ => ?_
        obtain ⟨_, hpa_i4, hpa_m4⟩ := pairAmp_fourth_moment_bound_of_scale hl h₀ P hD1 y.1.1 (wField y.1.1) p q
          hCD hBD (hwind y.1.1 hord _ _ (hwy p) (hwy q)) (hscale (wField y.1.1) hwy p q)
        have hpa_fld_i4 : Integrable (fun fld : FieldSpace D =>
            |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| ^ 4) (fieldMeasure D) :=
          hpa_i4.comp_fst _
        have hmaj_i : Integrable (fun fld : FieldSpace D =>
            8 * A ^ 4 * |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| ^ 4 + 8 * C_conn ^ 4) (fieldMeasure D) :=
          (hpa_fld_i4.const_mul _).add (integrable_const _)
        have hle_ae : ∀ᵐ fld ∂fieldMeasure D,
            ‖‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm (y, fld)).2 p q‖ ^ 4‖ₑ ≤
              ENNReal.ofReal (8 * A ^ 4 * |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| ^ 4 + 8 * C_conn ^ 4) := by
          refine hζ_ae.mono fun fld hζ => ?_
          rw [Real.enorm_eq_ofReal (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hoff := emitterCoupling_offDiag_eq hl h₀ P hDpos sl y.1.1 (wField y.1.1) y.2 fld
            (q0 (y.1.1, y.1.2, perm)) hpq (hwy p) (hwy q)
          have hpre_le : ‖emitterCouplingPre hl h₀ P sl y.1.1 (wField y.1.1) y.2 fld.1
              (q0 (y.1.1, y.1.2, perm)) p q‖ ≤ A * |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| := by
            unfold emitterCouplingPre selectedBohrCoupling fullPhysLin offDiagMat
            simp only [Matrix.smul_apply, smul_eq_mul, hpq, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hG1 := hG_bd _ _ (hwy p) (hwy q)
            have hB1 := blockFrameConj_entry_norm_le sl y.2 (q0 (y.1.1, y.1.2, perm))
              (hceil (y.1.1, y.1.2, perm)) p q
            rw [abs_of_nonneg hG1.1, ← mul_assoc, ← mul_assoc]
            calc sc * nativeGKernel lam (wField y.1.1 p) (wField y.1.1 q) *
                  |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| *
                    ‖blockFrameConj sl y.2 (q0 (y.1.1, y.1.2, perm)) p q‖
                ≤ sc * M_G * |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| * Real.sqrt M_ceil := by
                  gcongr; exact hG1.2
              _ = A * |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| := by ring
          have hadd_le : ‖((selectedBohrCouplingScale (canonicalHeatQ lam) *
              (Real.exp (-(D : ℝ)) / (D : ℝ) * fld.2.2) : ℝ) : ℂ)‖ ≤ C_conn := by
            have hζ_nn : 0 ≤ fld.2.2 := by linarith [hζ.1]
            have hDp : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
              abs_of_pos (Real.exp_pos (-(D : ℝ))), abs_of_pos hDp, abs_of_nonneg hζ_nn]
            have hexp : Real.exp (-(D : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) D])
            have hdiv : Real.exp (-(D : ℝ)) / (D : ℝ) ≤ 1 :=
              (div_le_one (Nat.cast_pos.mpr hDpos)).mpr (hexp.trans hD_ge1)
            calc |selectedBohrCouplingScale (canonicalHeatQ lam)| * (Real.exp (-(D : ℝ)) / (D : ℝ) * fld.2.2)
                ≤ |selectedBohrCouplingScale (canonicalHeatQ lam)| * (1 * 2) := by gcongr; exact hζ.2
              _ = C_conn := by dsimp only [C_conn, sc]; ring
          have htri : ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm (y, fld)).2 p q‖ ≤
              A * |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| + C_conn := by
            change ‖emitterCoupling hl h₀ P hDpos sl y.1.1 (wField y.1.1) y.2 fld (q0 (y.1.1, y.1.2, perm)) p q‖ ≤ _
            rw [hoff]; exact (norm_add_le _ _).trans (add_le_add hpre_le hadd_le)
          refine (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans ?_
          refine (hpow4 _ _ (by positivity) (by positivity)).trans ?_
          rw [mul_pow]; linarith
        refine (lintegral_mono_ae hle_ae).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hmaj_i (ae_of_all _ fun _ => by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (hpa_fld_i4.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        have hcomp_eq : (∫ fld : FieldSpace D, |pairAmp hl h₀ P y.1.1 (wField y.1.1) fld.1 p q| ^ 4 ∂fieldMeasure D) =
            ∫ Z_pair, |pairAmp hl h₀ P y.1.1 (wField y.1.1) Z_pair p q| ^ 4 ∂SoftClock.iid (Fin D × Fin D) := by
          unfold fieldMeasure; rw [integral_prod _ hpa_fld_i4]
          simp only [integral_const, probReal_univ, one_smul]
        rw [hcomp_eq]; dsimp only [B_tot]; gcongr
      refine (lintegral_mono_ae hinner).trans_lt ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
  have hsum_int : Integrable (fun s : W => ∑ r : Fin D × Fin D,
      ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 r.1 r.2‖ ^ 4) μW :=
    integrable_finset_sum _ fun r _ => hO_ent_int r.1 r.2
  refine (hsum_int.const_mul ((D : ℝ) ^ 8)).mono' hm_f.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := l2_opNorm_le_sum_abs (permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2
  rw [← Fintype.sum_prod_type'] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 4
  have hcs1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin D × Fin D)))
    (f := fun r => ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 r.1 r.2‖)
  have hcs2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin D × Fin D)))
    (f := fun r => ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 r.1 r.2‖ ^ 2)
  have hcard : ((Finset.univ : Finset (Fin D × Fin D)).card : ℝ) = (D : ℝ) ^ 2 := by
    simp [sq]
  rw [hcard] at hcs1 hcs2
  have h4_le : (∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 r.1 r.2‖) ^ 4 ≤
      (D : ℝ) ^ 6 * ∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 r.1 r.2‖ ^ 4 := by
    have hsum_nn : 0 ≤ (∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 r.1 r.2‖) ^ 2 :=
      sq_nonneg _
    have hp := pow_le_pow_left₀ hsum_nn hcs1 2
    rw [show ((∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 r.1 r.2‖) ^ 2) ^ 2 =
        (∑ r : Fin D × Fin D, ‖(permToEmitter hl h₀ P wField hJ₀ hJ q0 perm s).2 r.1 r.2‖) ^ 4 by ring, mul_pow] at hp
    refine hp.trans ((mul_le_mul_of_nonneg_left hcs2 (by positivity)).trans ?_)
    have hpow : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun _ => by ring
    simp_rw [hpow]; rw [← mul_assoc]; exact le_of_eq (by ring)
  exact h2.trans (h4_le.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ D by positivity) 6, sq_nonneg ((D : ℝ) - 1)])
    (Finset.sum_nonneg fun _ _ => by positivity)))

/-- All-dimension `MemLp O 4` for `emitterLawLegal` at every fixed dimension `2 ^ d` (`d ≥ 1`),
using only fixed-dimension winding and pair-scale bounds. -/
theorem emitterCoupling_memLp_four_legal {lam b₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ n, Measurable (Function.uncurry (P n)))
    (hPg : PairGrowth (chamber lam) P)
    {d J₀ J : ℕ} (hd : 1 ≤ d) {L_rate : ℝ} (hL : 0 ≤ L_rate) (r : Fin (2 ^ d) → Fin (2 ^ d) → ℝ)
    (wSpec wField : (Fin (2 ^ d) → ℝ) → Fin (2 ^ d) → ℝ)
    (hwSpec : Measurable wSpec) (hwField : Measurable wField)
    (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (q0 : FactorySpace (2 ^ d) J₀ → Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (hq0 : Measurable q0)
    {M_ceil : ℝ}
    (hceil : ∀ ω, Joint.Core (asBlocks (jointSlot (2 ^ d) J₀ J hJ₀ hJ ω.2.2) (q0 ω)) ((2 ^ d : ℕ) : ℝ) M_ceil)
    (hch : ∀ᵐ X ∂law lam (2 ^ d), ∀ k, |wField X k| ≤ chamber lam) :
    MemLp (fun x : EmitterState (2 ^ d) => x.2) 4
      (emitterLawLegal hl h₀ P L_rate r wSpec wField hJ₀ hJ q0) := by
  have hDpos : 0 < 2 ^ d := Nat.two_pow_pos d
  obtain ⟨C_D, hCD, hwind⟩ := wind_fixed_dim_bound hl h₀ (D := 2 ^ d)
  obtain ⟨B_D, hBD, hscale⟩ := pairAmpScale_fixed_dim_bound hl h₀ hPg hDpos
  refine memLp_four_of_integrable_norm_pow_four measurable_snd.aestronglyMeasurable ?_
  refine (integrable_and_integral_emitterLawLegal hl h₀ P hP hL r wSpec wField hwSpec hwField hJ₀ hJ q0 hq0
    (measurable_snd.norm.pow_const 4) fun perm => ?_).1
  exact permSample_coupling_norm_pow_four_integrable_of_scale hl h₀ P hP hd wField hwField hJ₀ hJ q0 hq0
    hCD hBD.le hceil hch (fun X _ x y hx hy => hwind X x y hx hy) hscale perm

end LegalEmitterLawAndMemLp

end SixBirdsBH.Replica.Gravitational.WallChart
