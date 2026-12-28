import SixBirdsBH.Replica.Gravitational.WallChartResponseOp
import SixBirdsBH.Replica.Gravitational.WallChartResponseHessDeriv
import SixBirdsBH.Replica.Gravitational.WallChartAdmissionProb

/-!
# M4B.3b File 1: Cell-to-Model Zero and First-Derivative Transfer, Schedule Instantiation, and Uniform Native Inverse Return

Establishes the zero-order and first-derivative response transfers for the cell-evaluated
comparison map `physMeanMap` on the actual selected law `effFactoryMeasure`:

1. **Section 1 (`EffScheduleAsymptotics`):** subpolynomial bounds on `K = effJ0 * effJ`,
   `effTheta⁻¹`, and sublogarithmic `(h_i + 1)^P`; superlogarithmic `effJ` decay; polynomial
   `δ_PM ≤ D^{-1/2}` decay via `factoryMeanCount_sub_wtPM_pos_l1_le`; occupancy floor
   `nMin ≥ D^{61/64}`; superpolynomial decay of `(goodAdmitted ∩ chartEventE ∩ pureCellConcEvent)^c`;
   and `geodesicWordMean_sub_nBar_le` occupancy stability.
2. **Section 2 (`ModelToNativeEff`):** instantiates `modelFourCycleObs_sub_native_hs_le` and
   `modelDerivHsOp_sub_cyclicTOpHs_le` on the actual selected law `(effMeanCount, effQ0)` using
   `coarseBlockCalibrated_cumulant1_and_2`, `normCumulantArray_herm_rev_four`, and
   `selectedEpsilonTotal_flat`.
3. **Section 3 (`CellToModelZeroAndDeriv1`):** proves `cellMeanMap_zero_tendsto_zero` and
   `cellDerivZero_sub_native_tendsto_zero` using `norm_cellFourCycleObs4_le`,
   `sampleFourCycleDeriv1_zero_inner_eq`, `measA_and_measGamma_calib_diff_le`,
   `meas_raw_sub_model_schur_le`, `measGamma` polarization + `modelGammaBilin_polarization_symm`,
   and the Hermitian length-6 trace-reversal symmetry `wordTrace_six_conj`.
4. **Section 4 (`CellDerivZeroUniformInverse`):** Banach-algebra Neumann perturbation lifting
   `cyclicTOp_uniform_hs_inverse` to an explicit continuous linear equivalence
   `e : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i)` with `e = physMeanMapDeriv1 ... i 0` and
   head-uniform inverse ceiling `‖e.symm‖ ≤ 4 * I_s`.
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
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsOp s h) := ⟨rfl⟩

/-- **Good/Bad Integral Split Without Set Measurability:**
uses `toMeasurable μ Gᶜ` (`Gᶜ ⊆ G_m`, `μ G_m = μ Gᶜ`) so any integrable `f` bounded by `B_good`
on `G` and `B_bad` everywhere satisfies `‖∫ f ∂μ‖ ≤ B_good + B_bad * (μ Gᶜ).toReal`. -/
private theorem norm_integral_le_good_bad {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → E} (hf : Integrable f μ) (G : Set α) {B_good B_bad : ℝ}
    (hBg_nn : 0 ≤ B_good)
    (hgood : ∀ w ∈ G, ‖f w‖ ≤ B_good) (hbad : ∀ w, ‖f w‖ ≤ B_bad) :
    ‖∫ w, f w ∂μ‖ ≤ B_good + B_bad * (μ Gᶜ).toReal := by
  let Gm : Set α := toMeasurable μ Gᶜ
  have hGm_meas : MeasurableSet Gm := measurableSet_toMeasurable μ Gᶜ
  have hsub : Gᶜ ⊆ Gm := subset_toMeasurable μ Gᶜ
  have hmeas_eq : μ Gm = μ Gᶜ := measure_toMeasurable Gᶜ
  have hdom : ∀ w, ‖f w‖ ≤ B_good + Gm.indicator (fun _ => B_bad) w := fun w => by
    by_cases hw : w ∈ Gm
    · rw [Set.indicator_of_mem hw]; exact (hbad w).trans (le_add_of_nonneg_left hBg_nn)
    · rw [Set.indicator_of_notMem hw, add_zero]
      have hwG : w ∈ G := by
        by_contra hnot; exact hw (hsub hnot)
      exact hgood w hwG
  have hint_dom : Integrable (fun w => B_good + Gm.indicator (fun _ => B_bad) w) μ :=
    (integrable_const B_good).add ((integrable_const B_bad).indicator hGm_meas)
  calc ‖∫ w, f w ∂μ‖
      ≤ ∫ w, ‖f w‖ ∂μ := norm_integral_le_integral_norm f
    _ ≤ ∫ w, (B_good + Gm.indicator (fun _ => B_bad) w) ∂μ := integral_mono hf.norm hint_dom hdom
    _ = B_good + B_bad * (μ Gm).toReal := by
        rw [integral_add (integrable_const B_good) ((integrable_const B_bad).indicator hGm_meas),
          integral_const, probReal_univ, one_smul, integral_indicator hGm_meas,
          setIntegral_const, smul_eq_mul, mul_comm]; rfl
    _ = B_good + B_bad * (μ Gᶜ).toReal := by rw [hmeas_eq]

local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤

local instance (lam b τ : ℝ) (D : ℕ) : IsProbabilityMeasure (physicalInterchangeMeasure lam b τ D) :=
  physicalInterchangeMeasure_isProbability lam b τ D

/-! ### Section 1: Effective-Schedule Asymptotics, Pure-Cell Concentration, and Occupancy Stability -/

section EffScheduleAsymptotics

theorem interchangeMeanCount_nonneg {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (ν : Measure (Equiv.Perm (Fin D))) (u : Fin J₀ × Fin J) :
    0 ≤ interchangeMeanCount hJ₀ hJ ν u :=
  integral_nonneg fun _ => Nat.cast_nonneg _

theorem interchangeMeanCount_sum {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (ν : Measure (Equiv.Perm (Fin D))) [IsProbabilityMeasure ν] :
    (∑ u : Fin J₀ × Fin J, interchangeMeanCount hJ₀ hJ ν u) = (D : ℝ) := by
  unfold interchangeMeanCount
  rw [← integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have hpt : ∀ perm : Equiv.Perm (Fin D),
      (∑ u : Fin J₀ × Fin J, (Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) : ℝ)) = (D : ℝ) := by
    intro perm; rw [← Nat.cast_sum]; congr 1; rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (rankEquiv (jointSlot D J₀ J hJ₀ hJ perm))).trans (Fintype.card_fin D)
  simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]

theorem interchangeMeanCount_fine_marginal {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (ν : Measure (Equiv.Perm (Fin D))) [IsProbabilityMeasure ν] (a : Fin J) :
    (∑ α : Fin J₀, interchangeMeanCount hJ₀ hJ ν (α, a) / (D : ℝ)) = (J : ℝ)⁻¹ := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rw [← Finset.sum_div]
  have hsum : (∑ α : Fin J₀, interchangeMeanCount hJ₀ hJ ν (α, a)) = ((D / J : ℕ) : ℝ) := by
    unfold interchangeMeanCount
    rw [← integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    have hpt : ∀ perm : Equiv.Perm (Fin D),
        (∑ α : Fin J₀, (Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (α, a)) : ℝ)) =
          ((D / J : ℕ) : ℝ) := by
      intro perm; rw [← Nat.cast_sum]; congr 1; rw [← Fintype.card_sigma]
      have e : (Σ α : Fin J₀, FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (α, a)) ≃
          {r : Fin D // r ∈ newCellSet D J a} :=
        { toFun := fun ⟨_, ⟨p, hp⟩⟩ => ⟨p, by
            have h2 := congrArg Prod.snd hp
            rw [newCellSet, Finset.mem_filter]
            refine ⟨Finset.mem_univ p, ?_⟩
            have hnc := jointSlot_newCoord hD hJ₀ hJ hJ₀D hJD perm p
            rw [h2] at hnc; simpa [newSlot] using hnc.symm⟩
          invFun := fun ⟨p, hp⟩ => ⟨(jointSlot D J₀ J hJ₀ hJ perm p).1, ⟨p, by
            refine Prod.ext rfl (Fin.ext ?_)
            rw [jointSlot_newCoord hD hJ₀ hJ hJ₀D hJD perm p]
            exact (Finset.mem_filter.mp hp).2⟩⟩
          left_inv := fun ⟨α, ⟨p, hp⟩⟩ => by
            have h1 : (jointSlot D J₀ J hJ₀ hJ perm p).1 = α := congrArg Prod.fst hp
            subst h1; rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
      exact card_newCellSet hD hJ hJD a
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
  rw [hsum]
  have hmul : ((J : ℝ) * ((D / J : ℕ) : ℝ)) = (D : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hJD
  field_simp [hDpos.ne', hJpos.ne']; linarith

theorem eff_K_le_rpow_eventually {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop,
      ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ≤ (((2 ^ L.N i : ℕ) : ℝ)) ^ δ := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hll_top : Tendsto (fun i => Real.log (Real.log (D i : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hDr_top)
  have hll_div : Tendsto (fun i => Real.log (Real.log (D i : ℝ)) / Real.log (D i : ℝ)) atTop (𝓝 0) := by
    have haux : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_one])
    exact haux.comp (Real.tendsto_log_atTop.comp hDr_top)
  have hk_log : ∀ᶠ i in atTop,
      (1 : ℝ) ≤ ((2 ^ selectedStage hl L i : ℕ) : ℝ) ∧
      ((2 ^ selectedStage hl L i : ℕ) : ℝ) ≤ Real.log (2 ^ L.N i) := by
    filter_upwards [prefixReady_eventually hl hc L] with i hp
    exact ⟨by exact_mod_cast Nat.succ_le_of_lt (Nat.two_pow_pos _), by simpa [Quenched.dimension] using hp.2.1.choose_spec.1⟩
  filter_upwards [eff_eq_selected_eventually hl hc L, hk_log,
    hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2))),
    hll_top.eventually (eventually_ge_atTop (max 1 (48 * c / δ))),
    hll_div.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 8 by positivity)),
    (Real.tendsto_log_atTop.comp hDr_top).eventually (eventually_ge_atTop (8 * (c + 1) / δ))]
    with i heff hki hDbig hll_ge hll_small hlog_big
  have hD_gt1 : 1 < (D i : ℝ) := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]) hDbig
  have hD_pos : 0 < (D i : ℝ) := lt_trans zero_lt_one hD_gt1
  have hlogD_pos : 0 < Real.log (D i : ℝ) := Real.log_pos hD_gt1
  have hy_pos : 0 < Real.log (Real.log (D i : ℝ)) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hll_ge)
  have hJ0_pos : (0 : ℝ) < (effJ0 hl c L i : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
  have hJ_pos : (0 : ℝ) < (effJ hl c L i : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
  rw [Real.rpow_def_of_pos hD_pos]
  refine (Real.exp_log (mul_pos hJ0_pos hJ_pos)).symm.trans_le (Real.exp_le_exp.mpr ?_)
  have hD_cast : (2 : ℝ) ^ L.N i = (D i : ℝ) := by dsimp only [D]; push_cast; rfl
  have hJ_eq : (effJ hl c L i : ℝ) = (effJ0 hl c L i : ℝ) *
      (2 : ℝ) ^ ⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ := by
    rw [heff.2.2.1, heff.2.1]; unfold slotsAt; push_cast; rw [hD_cast]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hJ_eq, Real.log_mul hJ0_pos.ne' (by positivity), Real.log_mul hJ0_pos.ne' (by positivity), Real.log_pow]
  have hlogJ0 : Real.log (effJ0 hl c L i : ℝ) ≤ Real.log (Real.log (D i : ℝ)) :=
    Real.log_le_log hJ0_pos (by rw [heff.2.1]; simpa [hD_cast] using hki.2)
  have hceil1 : (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) ≤
      12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hceil2 : (⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤
      c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity :
      0 ≤ c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2)).le hlog2_pos.le
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h; linarith
  have hc_term : c * (12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))) ≤ (δ / 4) * Real.log (D i : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hy_pos]
    have h1 : 48 * c ≤ δ * Real.log (Real.log (D i : ℝ)) :=
      ((div_le_iff₀ hδ).mp ((le_max_right _ _).trans hll_ge)).trans_eq (mul_comm _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hlogD_pos.le
    linarith
  have hll_term : Real.log (Real.log (D i : ℝ)) ≤ (δ / 8) * Real.log (D i : ℝ) :=
    ((div_lt_iff₀ hlogD_pos).mp hll_small).le
  have hconst_term : c + 1 ≤ (δ / 8) * Real.log (D i : ℝ) := by
    dsimp only [Function.comp_apply] at hlog_big
    have h1 : 8 * (c + 1) ≤ δ * Real.log (D i : ℝ) := ((div_le_iff₀ hδ).mp hlog_big).trans_eq (mul_comm _ _)
    linarith
  have hc_ceil : c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) ≤ (δ / 4) * Real.log (D i : ℝ) + c := by
    have h := mul_le_mul_of_nonneg_left hceil1 hc.le; linarith
  linarith

theorem eff_inv_theta_le_rpow_eventually {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, (effTheta hl c L i)⁻¹ ≤ (((2 ^ L.N i : ℕ) : ℝ)) ^ δ := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have haux : Tendsto (fun x : ℝ => Real.log (x + Real.exp (Real.exp 2)) / x ^ δ) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.exp (Real.exp 2))))
    have h2 : Tendsto (fun x : ℝ => ((x + Real.exp (Real.exp 2)) / x) ^ δ) atTop (𝓝 1) := by
      have ha : Tendsto (fun x : ℝ => (x + Real.exp (Real.exp 2)) / x) atTop (𝓝 1) := by
        have hb : Tendsto (fun x : ℝ => 1 + Real.exp (Real.exp 2) / x) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at hb
        exact hb.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
      simpa using (Real.continuousAt_rpow_const (1 : ℝ) δ (Or.inl one_ne_zero)).tendsto.comp ha
    have hm := h1.mul h2; rw [zero_mul] at hm
    refine hm.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply, id_eq]
      have hp : 0 < x + Real.exp (Real.exp 2) := by positivity
      rw [Real.div_rpow hp.le hx.le]
      field_simp [(Real.rpow_pos_of_pos hp _).ne', (Real.rpow_pos_of_pos hx _).ne'])
  filter_upwards [eff_eq_selected_eventually hl hc L,
    (haux.comp hDr_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2)))] with i heff hlt hDbig
  have hD0 : 0 < (D i : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hDbig
  have hlog_lt : Real.log ((D i : ℝ) + Real.exp (Real.exp 2)) < (D i : ℝ) ^ δ :=
    (div_lt_one (Real.rpow_pos_of_pos hD0 δ)).mp hlt
  have hll_le : Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))) ≤ (D i : ℝ) ^ δ :=
    (Real.log_le_self (Real.log_nonneg (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]))).trans hlog_lt.le
  have hθ_lo : (Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤ effTheta hl c L i := by
    rw [heff.2.2.2.1]; unfold selectedTheta slowScheduleTheta
    have hdim_eq : Quenched.dim (L.N i) = D i := by simp [D]
    rw [hdim_eq, one_div]; exact le_max_left _ _
  have hll_pos : 0 < Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))) :=
    Real.log_pos (by
      have h1 : Real.exp 1 < (D i : ℝ) + Real.exp (Real.exp 2) := by
        have := Real.exp_lt_exp.mpr (show (1 : ℝ) < Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
        linarith
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1)
  exact ((inv_anti₀ (inv_pos.mpr hll_pos) hθ_lo).trans_eq (inv_inv _)).trans hll_le

theorem eff_sublog_h_pow_le_rpow_eventually {lam : ℝ} (L : ComplexLaboratory lam)
    (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0))
    (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ((hSeq i : ℝ) + 1) ^ P ≤ (((2 ^ L.N i : ℕ) : ℝ)) ^ δ := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hlog_pow : Tendsto (fun i => (Real.log (D i : ℝ) + 1) ^ P / (D i : ℝ) ^ δ) atTop (𝓝 0) := by
    rcases P with _ | p'
    · simpa only [Function.comp_apply, pow_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_rpow_atTop hδ)).comp hDr_top
    · have he : (0 : ℝ) < δ / (((p' + 1 : ℕ) : ℝ) + 1) := by positivity
      have h1 : Tendsto (fun x : ℝ => (Real.log x + 1) / x ^ (δ / (((p' + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [add_div] using
          (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero.add
            (tendsto_const_nhds (x := (1 : ℝ)).div_atTop (tendsto_rpow_atTop he))
      have hp : Tendsto (fun x : ℝ => ((Real.log x + 1) / x ^ (δ / (((p' + 1 : ℕ) : ℝ) + 1))) ^ (p' + 1)) atTop (𝓝 0) := by
        simpa [zero_pow (Nat.succ_ne_zero p')] using h1.pow (p' + 1)
      refine squeeze_zero' ?_ ?_ (hp.comp hDr_top)
      · filter_upwards [hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
        exact div_nonneg (pow_nonneg (by linarith [Real.log_nonneg hi]) _) (by positivity)
      · filter_upwards [hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
        dsimp only [Function.comp_apply]
        have hD0 : 0 < (D i : ℝ) := by linarith
        rw [div_pow, ← Real.rpow_mul_natCast hD0.le]
        refine div_le_div_of_nonneg_left (pow_nonneg (by linarith [Real.log_nonneg hi]) _) (by positivity) ?_
        refine Real.rpow_le_rpow_of_exponent_le hi ?_
        have hpos : (0 : ℝ) < ((p' + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith [hδ]
  filter_upwards [hsub.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hlog_pow.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (2 : ℝ))] with i hhi hli hD2
  have hD0 : 0 < (D i : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (D i : ℝ) := Real.log_pos (by linarith)
  have hle : (hSeq i : ℝ) ≤ Real.log (D i : ℝ) := ((div_lt_one hlog_pos).mp hhi).le
  have h2 : (Real.log (D i : ℝ) + 1) ^ P ≤ (D i : ℝ) ^ δ :=
    ((div_lt_one (Real.rpow_pos_of_pos hD0 _)).mp hli).le
  exact (pow_le_pow_left₀ (by positivity) (by linarith) P).trans h2

theorem sublog_poly_mul_rpow_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0))
    (P_h P_K P_θ : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i =>
      ((hSeq i : ℝ) + 1) ^ P_h *
      ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ P_K *
      (effTheta hl c L i)⁻¹ ^ P_θ *
      (((2 ^ L.N i : ℕ) : ℝ)) ^ (-α)) atTop (𝓝 0) := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hh_ev := eff_sublog_h_pow_le_rpow_eventually L hSeq hsub P_h (show (0 : ℝ) < α / 6 by positivity)
  have hK_ev := eff_K_le_rpow_eventually hl hc L (show (0 : ℝ) < α / (6 * ((P_K : ℝ) + 1)) by positivity)
  have hθ_ev := eff_inv_theta_le_rpow_eventually hl hc L (show (0 : ℝ) < α / (6 * ((P_θ : ℝ) + 1)) by positivity)
  refine squeeze_zero' ?_ ?_ ((tendsto_rpow_neg_atTop (show (0 : ℝ) < α / 2 by positivity)).comp hDr_top)
  · filter_upwards [eff_eq_selected_eventually hl hc L, hDr_top.eventually (eventually_ge_atTop (1 : ℝ))]
      with i heff hD1
    have hθp : 0 < effTheta hl c L i := by
      rw [heff.2.2.2.1]; exact slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _
    positivity
  · filter_upwards [eff_eq_selected_eventually hl hc L, hh_ev, hK_ev, hθ_ev,
      hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i heff hhi hKi hθi hD1
    dsimp only [Function.comp_apply]
    have hD0 : 0 < (D i : ℝ) := by linarith
    have hθp : 0 < effTheta hl c L i := by
      rw [heff.2.2.2.1]; exact slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _
    have hKp : ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ P_K ≤ (D i : ℝ) ^ (α / 6) := by
      calc _ ≤ ((D i : ℝ) ^ (α / (6 * ((P_K : ℝ) + 1)))) ^ P_K := pow_le_pow_left₀ (by positivity) hKi P_K
        _ = (D i : ℝ) ^ ((α / (6 * ((P_K : ℝ) + 1))) * (P_K : ℝ)) := (Real.rpow_mul_natCast hD0.le _ _).symm
        _ ≤ (D i : ℝ) ^ (α / 6) := Real.rpow_le_rpow_of_exponent_le hD1 (by
            have hden : 0 < 6 * ((P_K : ℝ) + 1) := by positivity
            rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith)
    have hθp' : (effTheta hl c L i)⁻¹ ^ P_θ ≤ (D i : ℝ) ^ (α / 6) := by
      calc _ ≤ ((D i : ℝ) ^ (α / (6 * ((P_θ : ℝ) + 1)))) ^ P_θ := pow_le_pow_left₀ (by positivity) hθi P_θ
        _ = (D i : ℝ) ^ ((α / (6 * ((P_θ : ℝ) + 1))) * (P_θ : ℝ)) := (Real.rpow_mul_natCast hD0.le _ _).symm
        _ ≤ (D i : ℝ) ^ (α / 6) := Real.rpow_le_rpow_of_exponent_le hD1 (by
            have hden : 0 < 6 * ((P_θ : ℝ) + 1) := by positivity
            rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith)
    have hprod : ((hSeq i : ℝ) + 1) ^ P_h * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ P_K *
        (effTheta hl c L i)⁻¹ ^ P_θ ≤ (D i : ℝ) ^ (α / 2) := by
      calc _ ≤ (D i : ℝ) ^ (α / 6) * (D i : ℝ) ^ (α / 6) * (D i : ℝ) ^ (α / 6) :=
            mul_le_mul (mul_le_mul hhi hKp (by positivity) (by positivity)) hθp' (by positivity) (by positivity)
        _ = (D i : ℝ) ^ (α / 2) := by rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]; congr 1; ring
    calc _ ≤ (D i : ℝ) ^ (α / 2) * (D i : ℝ) ^ (-α) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (D i : ℝ) ^ (-(α / 2)) := by rw [← Real.rpow_add hD0]; congr 1; ring

theorem sublog_poly_mul_inv_J_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0))
    (P_h : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ P_h * ((effJ hl c L i : ℝ)) ^ (-α)) atTop (𝓝 0) := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hlogD_top : Tendsto (fun i => Real.log (D i : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hDr_top
  have hdom : Tendsto (fun i => (Real.log (D i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hlogD_top.atTop_add tendsto_const_nhds)
  have hrat : Tendsto (fun x : ℝ => ((P_h : ℝ) + 1) * Real.log (x + 1) * Real.log x / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log (x + 1) / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have ha := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hb : Tendsto (fun x : ℝ => ((x + 1) / x) ^ (1 / 4 : ℝ)) atTop (𝓝 1) := by
        have h' : Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 1) := by
          have h0 : Tendsto (fun x : ℝ => 1 + 1 / x) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          rw [add_zero] at h0
          exact h0.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
        simpa using (Real.continuousAt_rpow_const (1 : ℝ) (1 / 4 : ℝ) (Or.inl one_ne_zero)).tendsto.comp h'
      have hm := ha.mul hb; rw [zero_mul] at hm
      refine hm.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp only [Function.comp_apply, id_eq]
        have hp : 0 < x + 1 := by linarith
        rw [Real.div_rpow hp.le hx.le]
        field_simp [(Real.rpow_pos_of_pos hp _).ne', (Real.rpow_pos_of_pos hx _).ne'])
    have h2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    have hprod := (((h1.mul h2).mul h3).const_mul ((P_h : ℝ) + 1))
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxp : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
    rw [Real.rpow_neg hx.le]
    have h14 : x ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have h12 : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hlhs : ((P_h : ℝ) + 1) * (Real.log (x + 1) / x ^ (1 / 4 : ℝ) * (Real.log x / x ^ (1 / 4 : ℝ)) * (x ^ (1 / 2 : ℝ))⁻¹) =
        ((P_h : ℝ) + 1) * Real.log (x + 1) * Real.log x / (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) := by
      field_simp [h14, h12]
    rw [hlhs, hxp]
  refine squeeze_zero' ?_ ?_ hdom
  · exact Eventually.of_forall fun i =>
      mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eff_eq_selected_eventually hl hc L,
      hsub.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2))),
      (hrat.comp hlogD_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 12 * α * c by positivity))]
      with i heff hhi hDbig hrat_i
    have hD_gt1 : 1 < (D i : ℝ) := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]) hDbig
    have hlogD_pos : 0 < Real.log (D i : ℝ) := Real.log_pos hD_gt1
    have hll_pos : 0 < Real.log (Real.log (D i : ℝ)) := by
      have h1 : Real.exp 1 < Real.log (D i : ℝ) := by
        have h2 : Real.exp (Real.exp 1) < (D i : ℝ) :=
          lt_of_lt_of_le (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num))) hDbig
        rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) h2
      exact Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h1)
    have hJp : (0 : ℝ) < (effJ hl c L i : ℝ) := Nat.cast_pos.mpr (effJ_pos hl c L i)
    have hJ0_ge1 : (1 : ℝ) ≤ (effJ0 hl c L i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (effJ0_pos hl c L i)
    have hD_cast : (2 : ℝ) ^ L.N i = (D i : ℝ) := by dsimp only [D]; push_cast; rfl
    have hJ_lo : 12 * c * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)) ≤ Real.log (effJ hl c L i : ℝ) := by
      have hJ_eq : (effJ hl c L i : ℝ) = (effJ0 hl c L i : ℝ) *
          (2 : ℝ) ^ ⌈c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊ := by
        rw [heff.2.2.1, heff.2.1]; unfold slotsAt; push_cast; rw [hD_cast]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [hJ_eq, Real.log_mul (by linarith) (by positivity), Real.log_pow]
      have h0 : 0 ≤ Real.log (effJ0 hl c L i : ℝ) := Real.log_nonneg hJ0_ge1
      have hc1 := Nat.le_ceil (12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ)))
      have hc2 := Nat.le_ceil (c * (⌈12 * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))⌉₊ : ℝ) / Real.log 2)
      have hmul := mul_le_mul_of_nonneg_right hc2 hlog2_pos.le
      rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hc1 hc.le
      rw [← mul_div_assoc, show c * (12 * Real.log (D i : ℝ)) = 12 * c * Real.log (D i : ℝ) by ring] at hmul2
      linarith
    have hexp_le : ((P_h : ℝ) + 1) * Real.log (Real.log (D i : ℝ) + 1) ≤ α * Real.log (effJ hl c L i : ℝ) := by
      dsimp only [Function.comp_apply] at hrat_i
      have h1 : ((P_h : ℝ) + 1) * Real.log (Real.log (D i : ℝ) + 1) * Real.log (Real.log (D i : ℝ)) ≤
          12 * α * c * Real.log (D i : ℝ) := ((div_lt_iff₀ hlogD_pos).mp hrat_i).le
      have h2 : ((P_h : ℝ) + 1) * Real.log (Real.log (D i : ℝ) + 1) ≤
          α * (12 * c * Real.log (D i : ℝ) / Real.log (Real.log (D i : ℝ))) := by
        rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hll_pos]; linarith
      exact h2.trans (mul_le_mul_of_nonneg_left hJ_lo hα.le)
    have hpow_le : (Real.log (D i : ℝ) + 1) ^ (P_h + 1) ≤ (effJ hl c L i : ℝ) ^ α := by
      have hlp : 0 < Real.log (D i : ℝ) + 1 := by linarith
      rw [Real.rpow_def_of_pos hJp, ← Real.exp_log (pow_pos hlp (P_h + 1)), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_; push_cast; linarith
    have hh_le : ((hSeq i : ℝ) + 1) ^ P_h ≤ (Real.log (D i : ℝ) + 1) ^ P_h :=
      pow_le_pow_left₀ (by positivity) (by linarith [(div_lt_one hlogD_pos).mp hhi]) P_h
    rw [Real.rpow_neg hJp.le]
    calc ((hSeq i : ℝ) + 1) ^ P_h * ((effJ hl c L i : ℝ) ^ α)⁻¹
        ≤ (Real.log (D i : ℝ) + 1) ^ P_h * ((Real.log (D i : ℝ) + 1) ^ (P_h + 1))⁻¹ :=
          mul_le_mul hh_le (inv_anti₀ (pow_pos (by linarith) _) hpow_le) (by positivity) (by positivity)
      _ = (Real.log (D i : ℝ) + 1)⁻¹ := by
          rw [pow_succ]; field_simp [(by linarith : Real.log (D i : ℝ) + 1 ≠ 0)]

theorem sublog_poly_mul_dFine_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0))
    (P_h : ℕ) :
    Tendsto (fun i => ((hSeq i : ℝ) + 1) ^ P_h * coarseMeshDiam hl (effJ_pos hl c L i)) atTop (𝓝 0) := by
  have hlim := (sublog_poly_mul_inv_J_tendsto_zero hl hc L hSeq hsub P_h
    (show (0 : ℝ) < 2 / 3 by norm_num)).const_mul (quantileWidthConst hl)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun i => mul_nonneg (by positivity) (coarseMeshDiam_nonneg hl (effJ_pos hl c L i)))
    (fun i => ?_) hlim
  have h1 := mul_le_mul_of_nonneg_left (coarseMeshDiam_le hl (effJ_pos hl c L i))
    (by positivity : (0 : ℝ) ≤ ((hSeq i : ℝ) + 1) ^ P_h)
  linarith

theorem eff_deltaPM_le_rpow_eventually {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) :
    ∀ᶠ i in atTop,
      ∑ u : Fin (effJ0 hl c L i) × Fin (effJ hl c L i),
        |effMeanCount hl c L i u / ((2 ^ L.N i : ℕ) : ℝ) -
          wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
            (effTau hl c L i) (effB hl c L i) u| ≤
      (((2 ^ L.N i : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hC_pos : 0 < mehlerLipConst lam * quantileWidthConst hl :=
    mul_pos (mehlerLipConst_pos hl) (quantileWidthConst_pos hl)
  have hlog6 : Tendsto (fun x : ℝ => (4 * Real.log (x + Real.exp 1)) ^ 6 / x ^ (1 / 12 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log (x + Real.exp 1) / x ^ (1 / 72 : ℝ)) atTop (𝓝 0) := by
      have ha := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 72 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.exp 1)))
      have hb : Tendsto (fun x : ℝ => ((x + Real.exp 1) / x) ^ (1 / 72 : ℝ)) atTop (𝓝 1) := by
        have h' : Tendsto (fun x : ℝ => (x + Real.exp 1) / x) atTop (𝓝 1) := by
          have h0 : Tendsto (fun x : ℝ => 1 + Real.exp 1 / x) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          rw [add_zero] at h0
          exact h0.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne'])
        simpa using (Real.continuousAt_rpow_const (1 : ℝ) (1 / 72 : ℝ) (Or.inl one_ne_zero)).tendsto.comp h'
      have hm := ha.mul hb; rw [zero_mul] at hm
      refine hm.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        dsimp only [Function.comp_apply, id_eq]
        have hp : 0 < x + Real.exp 1 := by positivity
        rw [Real.div_rpow hp.le hx.le]
        field_simp [(Real.rpow_pos_of_pos hp _).ne', (Real.rpow_pos_of_pos hx _).ne'])
    have hp := (h1.pow 6).const_mul ((4 : ℝ) ^ 6)
    rw [zero_pow (by norm_num), mul_zero] at hp
    refine hp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_mul_natCast hx.le, mul_pow]; norm_num; ring
  have hθ5 : ∀ᶠ i in atTop, (effTheta hl c L i)⁻¹ ≤ (D i : ℝ) ^ (1 / 120 : ℝ) :=
    eff_inv_theta_le_rpow_eventually hl hc L (by norm_num)
  have hpre_small : Tendsto (fun i =>
      (D i : ℝ) ^ (-(7 / 2 : ℝ)) + mehlerLipConst lam * quantileWidthConst hl * (D i : ℝ) ^ (-(1 / 24 : ℝ)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 / 2 by norm_num)).comp hDr_top
    have h2 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 24 by norm_num)).comp hDr_top).const_mul
      (mehlerLipConst lam * quantileWidthConst hl)
    rw [mul_zero] at h2; simpa using h1.add h2
  filter_upwards [eff_eq_selected_eventually hl hc L, hθ5,
    (hlog6.comp hDr_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hpre_small.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (2 : ℝ))] with i heff hθi hlog6i hprei hD2
  have hJ0dvd : effJ0 hl c L i ∣ 2 ^ L.N i := effJ0_dvd hl c L i
  have hJdvd : effJ hl c L i ∣ 2 ^ L.N i := effJ_dvd hl c L i
  have hDpos : 0 < (D i : ℝ) := by linarith
  have hb0 : 0 < effB hl c L i := by rw [heff.2.2.2.2.1]; exact slowScheduleB_pos (selectedEpsilonTotal_pos hl L i) _
  have hb1 : effB hl c L i ≤ 1 := by rw [heff.2.2.2.2.1]; exact slowScheduleB_le_one (selectedEpsilonTotal_pos hl L i) _
  have hτ0 : 0 < effTau hl c L i := by rw [heff.2.2.2.2.2]; exact slowScheduleTau_pos _
  have hθ_eq : effTau hl c L i * effB hl c L i = effTheta hl c L i := by
    rw [heff.2.2.2.2.2, heff.2.2.2.2.1, heff.2.2.2.1]; exact slowSchedule_tau_mul_b _ _
  have hθp : 0 < effTheta hl c L i := by rw [← hθ_eq]; positivity
  have hsum_eq :
      (∑ u : Fin (effJ0 hl c L i) × Fin (effJ hl c L i),
        |effMeanCount hl c L i u / (D i : ℝ) -
          wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (effTau hl c L i) (effB hl c L i) u|) =
      ∑ u : Fin (2 ^ selectedStage hl L i) × Fin (slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i)),
        |factoryMeanCount lam (c := c) (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i u / (D i : ℝ) -
          wtPM_pos hl (Nat.two_pow_pos (selectedStage hl L i))
            (slotsAt_pos (c := c) (D := 2 ^ L.N i) (Nat.two_pow_pos (selectedStage hl L i)))
            (selectedTau L i) (selectedB hl L i) u| := by
    have hgen : ∀ {J₀₁ J₀₂ J₁ J₂ : ℕ} (h1 : J₀₁ = J₀₂) (h2 : J₁ = J₂)
        (hJ₀₁ : 0 < J₀₁) (hJ₁ : 0 < J₁) (hJ₀₂ : 0 < J₀₂) (hJ₂ : 0 < J₂)
        {b₁ b₂ τ₁ τ₂ : ℝ} (hb : b₁ = b₂) (hτ : τ₁ = τ₂),
        (∑ u : Fin J₀₁ × Fin J₁,
          |interchangeMeanCount hJ₀₁ hJ₁ (physicalInterchangeMeasure lam b₁ τ₁ (2 ^ L.N i)) u / (D i : ℝ) -
            wtPM_pos hl hJ₀₁ hJ₁ τ₁ b₁ u|) =
        ∑ u : Fin J₀₂ × Fin J₂,
          |interchangeMeanCount hJ₀₂ hJ₂ (physicalInterchangeMeasure lam b₂ τ₂ (2 ^ L.N i)) u / (D i : ℝ) -
            wtPM_pos hl hJ₀₂ hJ₂ τ₂ b₂ u| := by
      intro J₀₁ J₀₂ J₁ J₂ h1 h2 _ _ _ _ b₁ b₂ τ₁ τ₂ hb hτ; subst h1; subst h2; subst hb; subst hτ; rfl
    exact hgen heff.2.1 heff.2.2.1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (Nat.two_pow_pos _) (slotsAt_pos (Nat.two_pow_pos _)) heff.2.2.2.2.1 heff.2.2.2.2.2
  rw [hsum_eq]
  have hJ0dvd' : 2 ^ selectedStage hl L i ∣ 2 ^ L.N i := by rwa [← heff.2.1]
  have hJdvd' : slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i) ∣ 2 ^ L.N i := by
    have := hJdvd; rwa [heff.2.2.1] at this
  have hΔ : ∀ l : Fin (2 ^ L.N i), width hl (Nat.two_pow_pos (L.N i)) l ≤
      quantileWidthConst hl * (D i : ℝ) ^ (-(2 / 3 : ℝ)) := fun l => width_le_quantileWidthConst hl _ l
  have hl1 := factoryMeanCount_sub_wtPM_pos_l1_le hl (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i
    (by rwa [← heff.2.2.2.2.1]) (by rwa [← heff.2.2.2.2.1]) (by rw [← heff.2.2.2.2.2]; exact hτ0.le)
    hJ0dvd' hJdvd' hΔ
  refine hl1.trans ?_
  rw [← heff.2.2.2.2.2, ← heff.2.2.2.2.1]
  have hτeq : effTau hl c L i = 4 * Real.log ((D i : ℝ) + Real.exp 1) := by
    rw [heff.2.2.2.2.2]; unfold selectedTau slowScheduleTau Quenched.dim; simp [D]
  have hexp_le : Real.exp (-effTau hl c L i) ≤ (D i : ℝ) ^ (-(4 : ℝ)) := by
    rw [hτeq, Real.rpow_def_of_pos hDpos]; refine Real.exp_le_exp.mpr ?_
    linarith [Real.log_le_log hDpos (by linarith [Real.exp_pos 1] : (D i : ℝ) ≤ (D i : ℝ) + Real.exp 1)]
  have hτ6_le : (effTau hl c L i) ^ 6 ≤ (D i : ℝ) ^ (1 / 12 : ℝ) := by
    rw [hτeq]; dsimp only [Function.comp_apply] at hlog6i
    exact ((div_lt_one (Real.rpow_pos_of_pos hDpos _)).mp hlog6i).le
  have hθ5_le : (effTheta hl c L i)⁻¹ ^ 5 ≤ (D i : ℝ) ^ (1 / 24 : ℝ) := by
    calc (effTheta hl c L i)⁻¹ ^ 5 ≤ ((D i : ℝ) ^ (1 / 120 : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hθi 5
      _ = (D i : ℝ) ^ (1 / 24 : ℝ) := by rw [← Real.rpow_mul_natCast hDpos.le]; norm_num
  have hb_inv5 : effTau hl c L i * ((effB hl c L i) ^ 5)⁻¹ = (effTau hl c L i) ^ 6 * (effTheta hl c L i)⁻¹ ^ 5 := by
    have hb_eq : effB hl c L i = effTheta hl c L i / effTau hl c L i := by
      rw [← hθ_eq, mul_div_cancel_left₀ _ hτ0.ne']
    rw [hb_eq]; field_simp [hθp.ne', hτ0.ne']
  have hterm2 : effTau hl c L i * (mehlerLipConst lam * ((effB hl c L i) ^ 5)⁻¹ *
      (quantileWidthConst hl * (D i : ℝ) ^ (-(2 / 3 : ℝ)))) ≤
      mehlerLipConst lam * quantileWidthConst hl * (D i : ℝ) ^ (-(13 / 24 : ℝ)) := by
    have hrew : effTau hl c L i * (mehlerLipConst lam * ((effB hl c L i) ^ 5)⁻¹ *
        (quantileWidthConst hl * (D i : ℝ) ^ (-(2 / 3 : ℝ)))) =
        mehlerLipConst lam * quantileWidthConst hl *
        ((effTau hl c L i * ((effB hl c L i) ^ 5)⁻¹) * (D i : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
    rw [hrew, hb_inv5]
    refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
    calc _ ≤ (D i : ℝ) ^ (1 / 12 : ℝ) * (D i : ℝ) ^ (1 / 24 : ℝ) * (D i : ℝ) ^ (-(2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hτ6_le hθ5_le (by positivity) (by positivity)) (by positivity)
      _ = (D i : ℝ) ^ (-(13 / 24 : ℝ)) := by rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; congr 1; norm_num
  have hfin : (D i : ℝ) ^ (-(4 : ℝ)) +
      mehlerLipConst lam * quantileWidthConst hl * (D i : ℝ) ^ (-(13 / 24 : ℝ)) ≤ (D i : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsplit1 : (D i : ℝ) ^ (-(4 : ℝ)) = (D i : ℝ) ^ (-(7 / 2 : ℝ)) * (D i : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have hsplit2 : (D i : ℝ) ^ (-(13 / 24 : ℝ)) = (D i : ℝ) ^ (-(1 / 24 : ℝ)) * (D i : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hDpos]; norm_num
    rw [hsplit1, hsplit2, show (D i : ℝ) ^ (-(7 / 2 : ℝ)) * (D i : ℝ) ^ (-(1 / 2 : ℝ)) +
        mehlerLipConst lam * quantileWidthConst hl * ((D i : ℝ) ^ (-(1 / 24 : ℝ)) * (D i : ℝ) ^ (-(1 / 2 : ℝ))) =
        ((D i : ℝ) ^ (-(7 / 2 : ℝ)) + mehlerLipConst lam * quantileWidthConst hl * (D i : ℝ) ^ (-(1 / 24 : ℝ))) *
          (D i : ℝ) ^ (-(1 / 2 : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_right hprei.le (by positivity)).trans_eq (one_mul _)
  linarith

theorem eff_nMin_lower_eventually {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) :
    ∀ᶠ i in atTop,
      (∀ u : Fin (effJ0 hl c L i) × Fin (effJ hl c L i),
        2 * (((2 ^ L.N i : ℕ) : ℝ)) ^ (61 / 64 : ℝ) ≤ effMeanCount hl c L i u) ∧
      (∀ perm : Equiv.Perm (Fin (2 ^ L.N i)),
        occAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) perm →
        ∀ u : Fin (effJ0 hl c L i) × Fin (effJ hl c L i),
          (((2 ^ L.N i : ℕ) : ℝ)) ^ (61 / 64 : ℝ) ≤
            Joint.size (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
              (effJ0_pos hl c L i) (effJ_pos hl c L i) perm) u)) := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  let c₀ : ℝ := 1 - Real.exp (-mehlerLowerConst lam)
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mehlerLowerConst_pos hl)))
  filter_upwards [eff_eq_selected_eventually hl hc L,
    eff_K_le_rpow_eventually hl hc L (show (0 : ℝ) < 1 / 64 by norm_num),
    eff_inv_theta_le_rpow_eventually hl hc L (show (0 : ℝ) < 1 / 64 by norm_num),
    hDr_top.eventually (eventually_ge_atTop (max 256 ((4 / c₀) ^ (64 : ℕ))))]
    with i heff hKi hθi hDbig
  have hJ0dvd : effJ0 hl c L i ∣ 2 ^ L.N i := effJ0_dvd hl c L i
  have hJdvd : effJ hl c L i ∣ 2 ^ L.N i := effJ_dvd hl c L i
  have hDge256 : 256 ≤ (D i : ℝ) := (le_max_left _ _).trans hDbig
  have hDpos : 0 < (D i : ℝ) := by linarith
  have hb0 : 0 < effB hl c L i := by rw [heff.2.2.2.2.1]; exact slowScheduleB_pos (selectedEpsilonTotal_pos hl L i) _
  have hb1 : effB hl c L i ≤ 1 := by rw [heff.2.2.2.2.1]; exact slowScheduleB_le_one (selectedEpsilonTotal_pos hl L i) _
  have hτ0 : 0 < effTau hl c L i := by rw [heff.2.2.2.2.2]; exact slowScheduleTau_pos _
  have hθ_eq : effTau hl c L i * effB hl c L i = effTheta hl c L i := by
    rw [heff.2.2.2.2.2, heff.2.2.2.2.1, heff.2.2.2.1]; exact slowSchedule_tau_mul_b _ _
  have hθ1 : effTau hl c L i * effB hl c L i ≤ 1 := by
    rw [hθ_eq, heff.2.2.2.1]; exact slowScheduleTheta_le_one (selectedEpsilonTotal_pos hl L i) _
  have hθp : 0 < effTheta hl c L i := by rw [← hθ_eq]; positivity
  have hKpos : 0 < (effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (effJ0_pos hl c L i)) (Nat.cast_pos.mpr (effJ_pos hl c L i))
  have hmean_ge : ∀ u : Fin (effJ0 hl c L i) × Fin (effJ hl c L i),
      2 * (D i : ℝ) ^ (61 / 64 : ℝ) ≤ effMeanCount hl c L i u := fun ⟨α, a⟩ => by
    have hgen : ∀ {J₀₁ J₀₂ J₁ J₂ : ℕ} (h1 : J₀₁ = J₀₂) (h2 : J₁ = J₂)
        (hJ₀₁ : 0 < J₀₁) (hJ₁ : 0 < J₁) (hJ₀₂ : 0 < J₀₂) (hJ₂ : 0 < J₂)
        {b₁ b₂ τ₁ τ₂ : ℝ} (hb : b₁ = b₂) (hτ : τ₁ = τ₂),
        (∀ u : Fin J₀₂ × Fin J₂,
          (c₀ / 2) * (τ₂ * b₂) * (D i : ℝ) / ((J₀₂ : ℝ) * (J₂ : ℝ)) ≤
            interchangeMeanCount hJ₀₂ hJ₂ (physicalInterchangeMeasure lam b₂ τ₂ (2 ^ L.N i)) u) →
        (∀ u : Fin J₀₁ × Fin J₁,
          (c₀ / 2) * (τ₁ * b₁) * (D i : ℝ) / ((J₀₁ : ℝ) * (J₁ : ℝ)) ≤
            interchangeMeanCount hJ₀₁ hJ₁ (physicalInterchangeMeasure lam b₁ τ₁ (2 ^ L.N i)) u) := by
      intro J₀₁ J₀₂ J₁ J₂ h1 h2 _ _ _ _ b₁ b₂ τ₁ τ₂ hb hτ h; subst h1; subst h2; subst hb; subst hτ; exact h
    have hlow : (c₀ / 2) * effTheta hl c L i * (D i : ℝ) / ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ≤
        effMeanCount hl c L i (α, a) := by
      rw [← hθ_eq]
      refine hgen heff.2.1 heff.2.2.1 (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (Nat.two_pow_pos _) (slotsAt_pos (Nat.two_pow_pos _)) heff.2.2.2.2.1 heff.2.2.2.2.2 ?_ (α, a)
      intro ⟨β, b'⟩
      have hJ0dvd' : 2 ^ selectedStage hl L i ∣ 2 ^ L.N i := by rwa [← heff.2.1]
      have hJdvd' : slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i) ∣ 2 ^ L.N i := by
        have := hJdvd; rwa [heff.2.2.1] at this
      have hlow0 := physical_factoryMeanCount_ge_floor hl (selectedB hl L) (selectedTau L) L.N (selectedStage hl L) i
        (by rwa [← heff.2.2.2.2.1]) (by rwa [← heff.2.2.2.2.1]) (by rwa [← heff.2.2.2.2.2])
        (by rwa [← heff.2.2.2.2.1, ← heff.2.2.2.2.2]) hJ0dvd' hJdvd' β b'
      refine le_trans ?_ hlow0
      have htau_pos : 0 < selectedTau L i := by rwa [← heff.2.2.2.2.2]
      have hb_pos : 0 < selectedB hl L i := by rwa [← heff.2.2.2.2.1]
      have h1 : (c₀ / 2) * (selectedTau L i * selectedB hl L i) * (D i : ℝ) /
            ((2 ^ selectedStage hl L i : ℕ) * (slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i) : ℕ)) ≤
          c₀ * (selectedTau L i * selectedB hl L i) * (D i : ℝ) /
            ((2 ^ selectedStage hl L i : ℕ) * (slotsAt c (2 ^ L.N i) (2 ^ selectedStage hl L i) : ℕ)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : c₀ / 2 ≤ c₀) (by positivity))
            (by positivity)) (by positivity)
      simpa [c₀, D, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
    refine le_trans ?_ hlow
    have hDb1 : 4 / c₀ ≤ (D i : ℝ) ^ (1 / 64 : ℝ) := by
      have h1 : (4 / c₀) ^ (64 : ℕ) ≤ (D i : ℝ) := (le_max_right _ _).trans hDbig
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 64)
      rw [← Real.rpow_natCast (4 / c₀) 64, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have hθ_ge : ((D i : ℝ) ^ (1 / 64 : ℝ))⁻¹ ≤ effTheta hl c L i := by
      have := inv_anti₀ (inv_pos.mpr hθp) hθi; rwa [inv_inv] at this
    have h1 : 2 * (D i : ℝ) ^ (61 / 64 : ℝ) ≤ (c₀ / 2) * (D i : ℝ) ^ (62 / 64 : ℝ) := by
      have h4 : 4 ≤ c₀ * (D i : ℝ) ^ (1 / 64 : ℝ) := ((div_le_iff₀ hc₀).mp hDb1).trans_eq (mul_comm _ _)
      have h62 : (D i : ℝ) ^ (62 / 64 : ℝ) = (D i : ℝ) ^ (61 / 64 : ℝ) * (D i : ℝ) ^ (1 / 64 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      rw [h62]; nlinarith [Real.rpow_nonneg hDpos.le (61 / 64 : ℝ)]
    have h2 : (c₀ / 2) * (D i : ℝ) ^ (62 / 64 : ℝ) ≤
        (c₀ / 2) * effTheta hl c L i * (D i : ℝ) / ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) := by
      have h62 : (D i : ℝ) ^ (62 / 64 : ℝ) = ((D i : ℝ) ^ (1 / 64 : ℝ))⁻¹ * (D i : ℝ) / (D i : ℝ) ^ (1 / 64 : ℝ) := by
        rw [eq_div_iff (by positivity), ← Real.rpow_add hDpos]; norm_num
        rw [eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity), ← Real.rpow_add hDpos]; norm_num
      rw [h62]
      calc _ ≤ (c₀ / 2) * (effTheta hl c L i * (D i : ℝ) / (D i : ℝ) ^ (1 / 64 : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_ge hDpos.le) (by positivity)) (by positivity)
        _ ≤ (c₀ / 2) * (effTheta hl c L i * (D i : ℝ) / ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hKpos hKi) (by positivity)
        _ = _ := by ring
    exact h1.trans h2
  refine ⟨hmean_ge, fun perm hocc u => ?_⟩
  have hoh : factoryOccTol L.N i ≤ 1 / 2 := by
    unfold factoryOccTol
    have h1 : (2 : ℝ) ≤ (D i : ℝ) ^ (1 / 8 : ℝ) := by
      have h2 : (2 : ℝ) ^ (8 : ℕ) ≤ (D i : ℝ) := by linarith [hDge256]
      have h3 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ)) h2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h3; norm_num at h3; exact h3
    change (D i : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 2
    rw [Real.rpow_neg hDpos.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hDpos _) (by norm_num)).mpr (by norm_num; exact h1)
  have hu := hocc.2 u
  have hle : (1 - factoryOccTol L.N i) * effMeanCount hl c L i u ≤
      Joint.size (FibreOf (jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i)
        (effJ0_pos hl c L i) (effJ_pos hl c L i) perm) u) := by
    have h1 := (abs_le.mp hu).1; dsimp only [Joint.size] at *; linarith
  have hm := hmean_ge u
  have hm_nn : 0 ≤ effMeanCount hl c L i u := le_trans (by positivity) hm
  nlinarith

theorem eff_theta_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) (L : ComplexLaboratory lam) :
    Tendsto (effTheta hl c L) atTop (𝓝 0) := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have h1 : Tendsto (fun i => (Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (hDr_top.atTop_add tendsto_const_nhds)))
  have h2 : Tendsto (fun i => (Real.log (Real.exp 1 + 1 / selectedEpsilonTotal hl L i))⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun i => (selectedEpsilonTotal hl L i)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (selectedEpsilonTotal_tendsto_zero hl L) (Eventually.of_forall fun i => selectedEpsilonTotal_pos hl L i))
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (Real.exp 1) (by simpa [one_div] using hinv)))
  have hmax : Tendsto (fun i => max (Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))))⁻¹
      (Real.log (Real.exp 1 + 1 / selectedEpsilonTotal hl L i))⁻¹) atTop (𝓝 0) := by
    simpa using h1.max h2
  refine hmax.congr' ?_
  filter_upwards [eff_eq_selected_eventually hl hc L] with i heff
  rw [heff.2.2.2.1]; unfold selectedTheta slowScheduleTheta
  have hdim_eq : Quenched.dim (L.N i) = D i := by simp [D]
  rw [hdim_eq]; simp [one_div]

theorem eff_inv_theta_pow_mul_inv_tau_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) (R : ℕ) :
    Tendsto (fun i => (effTheta hl c L i)⁻¹ ^ R * (effTau hl c L i)⁻¹) atTop (𝓝 0) := by
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hlogD_top : Tendsto (fun i => Real.log ((D i : ℝ) + Real.exp (Real.exp 2))) atTop atTop :=
    Real.tendsto_log_atTop.comp (hDr_top.atTop_add tendsto_const_nhds)
  have hrat : Tendsto (fun x : ℝ => (Real.log x) ^ R / x) atTop (𝓝 0) := by
    simpa [one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 R one_ne_zero
  have hdom : Tendsto (fun i => (Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2)))) ^ R /
      Real.log ((D i : ℝ) + Real.exp (Real.exp 2))) atTop (𝓝 0) := hrat.comp hlogD_top
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eff_eq_selected_eventually hl hc L] with i heff
    have hθp : 0 < effTheta hl c L i := by
      rw [heff.2.2.2.1]; exact slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _
    have hτp : 0 < effTau hl c L i := by rw [heff.2.2.2.2.2]; exact slowScheduleTau_pos _
    positivity
  · filter_upwards [eff_eq_selected_eventually hl hc L,
      hDr_top.eventually (eventually_ge_atTop (Real.exp (Real.exp 2)))] with i heff hDbig
    have hD0 : 0 < (D i : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hDbig
    have hθ_lo : (Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))))⁻¹ ≤ effTheta hl c L i := by
      rw [heff.2.2.2.1]; unfold selectedTheta slowScheduleTheta
      have hdim_eq : Quenched.dim (L.N i) = D i := by simp [D]
      rw [hdim_eq, one_div]; exact le_max_left _ _
    have hll_pos : 0 < Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))) :=
      Real.log_pos (by
        have h1 : Real.exp 1 < (D i : ℝ) + Real.exp (Real.exp 2) := by
          have := Real.exp_lt_exp.mpr (show (1 : ℝ) < Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
          linarith
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1)
    have hθ_inv : (effTheta hl c L i)⁻¹ ≤ Real.log (Real.log ((D i : ℝ) + Real.exp (Real.exp 2))) :=
      (inv_anti₀ (inv_pos.mpr hll_pos) hθ_lo).trans_eq (inv_inv _)
    have hτ_ge : Real.log ((D i : ℝ) + Real.exp (Real.exp 2)) ≤ effTau hl c L i := by
      rw [heff.2.2.2.2.2]; unfold selectedTau slowScheduleTau
      have hdim_eq : Quenched.dim (L.N i) = D i := by simp [D]
      rw [hdim_eq]
      have hle : (D i : ℝ) + Real.exp (Real.exp 2) ≤ ((D i : ℝ) + Real.exp 1) ^ 4 := by
        have h1 : (D i : ℝ) + Real.exp (Real.exp 2) ≤ 2 * (D i : ℝ) := by linarith
        have h2 : (2 : ℝ) ≤ (D i : ℝ) := by
          have : (2 : ℝ) ≤ Real.exp (Real.exp 2) := by
            linarith [Real.add_one_le_exp (Real.exp 2), Real.add_one_le_exp (2 : ℝ)]
          linarith
        have h3 : 2 * (D i : ℝ) ≤ (D i : ℝ) ^ 4 := by
          have hsq : (4 : ℝ) ≤ (D i : ℝ) ^ 2 := by nlinarith
          have hcu : (8 : ℝ) ≤ (D i : ℝ) ^ 3 := by nlinarith
          nlinarith
        have h4 : (D i : ℝ) ^ 4 ≤ ((D i : ℝ) + Real.exp 1) ^ 4 :=
          pow_le_pow_left₀ hD0.le (by linarith [Real.exp_pos 1]) 4
        linarith
      calc Real.log ((D i : ℝ) + Real.exp (Real.exp 2))
          ≤ Real.log (((D i : ℝ) + Real.exp 1) ^ 4) := Real.log_le_log (by positivity) hle
        _ = 4 * Real.log ((D i : ℝ) + Real.exp 1) := by rw [Real.log_pow]; norm_num
    have hlog_pos : 0 < Real.log ((D i : ℝ) + Real.exp (Real.exp 2)) :=
      Real.log_pos (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2])
    have hθp : 0 < effTheta hl c L i := lt_of_lt_of_le (inv_pos.mpr hll_pos) hθ_lo
    rw [div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hθp).le hθ_inv R)
      (inv_anti₀ hlog_pos hτ_ge) (inv_nonneg.mpr (hlog_pos.le.trans hτ_ge)) (by positivity)

/-- Canonical head-independent permanent-event constants `(A_star, G_star)` shared across all M4B.3b/M4B.4 modules. -/
def effAStar {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) : ℝ :=
  (eff_goodAdmitted_and_chartEventE_compl_superpoly hl hs).choose

def effGStar {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) : ℝ :=
  (eff_goodAdmitted_and_chartEventE_compl_superpoly hl hs).choose_spec.choose

theorem effAStar_pos {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) : 0 < effAStar hl hs :=
  (eff_goodAdmitted_and_chartEventE_compl_superpoly hl hs).choose_spec.choose_spec.1

theorem effGStar_pos {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) : 0 < effGStar hl hs :=
  (eff_goodAdmitted_and_chartEventE_compl_superpoly hl hs).choose_spec.choose_spec.2.1

theorem eff_good_chart_compl_superpoly {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s)
    (published : MeckesMeckesCor17) {c : ℝ} (hc : 0 < c)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ) (r : ℕ) :
    Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (effFactoryMeasure hl c L i
          {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
            chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) (effAStar hl hs) (effGStar hl hs) w.2.2 w.2.1)}).toReal)
      atTop (𝓝 0) :=
  (eff_goodAdmitted_and_chartEventE_compl_superpoly hl hs).choose_spec.choose_spec.2.2 published hc L hSeq r

theorem eff_good_chart_conc_compl_superpoly
    {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s)
    (published : MeckesMeckesCor17) {c : ℝ} (hc : 0 < c)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ) (r : ℕ) :
    Tendsto (fun i =>
      (((2 ^ L.N i : ℕ) : ℝ) ^ r) *
        (effFactoryMeasure hl c L i
          {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
            chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
              (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
              (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) (effAStar hl hs) (effGStar hl hs) w.2.2 w.2.1 ∧
            pureCellConcEvent (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i)
              w.2.2 (effQ0 hl c L i) ((((2 ^ L.N i : ℕ) : ℝ)) ^ (-(3 / 8 : ℝ))) w.2.1)}).toReal)
      atTop (𝓝 0) := by
  let A_star := effAStar hl hs
  let G_star := effGStar hl hs
  have hgc := eff_good_chart_compl_superpoly hl hs published hc L hSeq r
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  let Mbar := selectedMbar lam
  have hMbar_ge1 : 1 ≤ Mbar := selectedMbar_ge_one lam
  let cExp : ℝ := (3456 * Mbar ^ 12)⁻¹
  have hcExp : 0 < cExp := by dsimp only [cExp]; positivity
  have hexp_lim : Tendsto (fun i =>
      8 * (D i : ℝ) ^ (r + 1) * Real.exp (-cExp * (D i : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun x : ℝ => x ^ (2 * (r + 1)) * Real.exp (-cExp * x)) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * (r + 1))).comp
        (Tendsto.const_mul_atTop hcExp tendsto_id)
      have h1 := h0.const_mul (cExp ^ (2 * (r + 1)))⁻¹
      rw [mul_zero] at h1
      refine h1.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
        dsimp only [Function.comp_apply, id_eq]; rw [mul_pow]; field_simp [hcExp.ne'])
    have hcomp := (hpoly.comp ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hDr_top)).const_mul 8
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hD1
    dsimp only [Function.comp_apply]
    have hD0 : 0 < (D i : ℝ) := by linarith
    rw [← Real.rpow_natCast ((D i : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hD0.le]
    have hexp : (1 / 2 : ℝ) * ((2 * (r + 1) : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, mul_assoc]
  have hsum_lim := hgc.add hexp_lim
  rw [add_zero] at hsum_lim
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg) ?_ hsum_lim
  filter_upwards [eff_eq_selected_eventually hl hc L,
    eff_K_le_rpow_eventually hl hc L (show (0 : ℝ) < 1 / 64 by norm_num),
    selectedQ0_refAdmitted_eventually hl hc L,
    hDr_top.eventually (eventually_ge_atTop (16 : ℝ))] with i heff hKi hsel hD16
  have hD0 : 0 < (D i : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D i : ℝ) := by linarith
  have hD2 : 2 ≤ 2 ^ L.N i := by
    have : (2 : ℝ) ≤ ((2 ^ L.N i : ℕ) : ℝ) := by dsimp only [D] at hD16; linarith
    exact_mod_cast this
  have hN1 : 1 ≤ L.N i := by
    by_contra hlt; push_neg at hlt
    have h0 : L.N i = 0 := Nat.lt_one_iff.mp hlt
    have : 2 ^ L.N i = 1 := by simp [h0]
    omega
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
  let μ := effFactoryMeasure hl c L i
  let E1 := {w : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) |
    ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
      chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1)}
  let E2 := {w : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) |
    ¬ pureCellConcEvent (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i)
        w.2.2 (effQ0 hl c L i) ((D i : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1}
  let E0 := {w : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) |
      ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
        chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1 ∧
        pureCellConcEvent (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i)
          w.2.2 (effQ0 hl c L i) ((D i : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1)}
  have hsub_u : E0 ⊆ E1 ∪ E2 := by
    intro w hw; simp only [Set.mem_union, Set.mem_setOf_eq, E0, E1, E2] at hw ⊢; tauto
  have hunion : (μ E0).toReal ≤ (μ E1).toReal + (μ E2).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ E1, measure_ne_top μ E2⟩)
      ((measure_mono hsub_u).trans (measure_union_le E1 E2))
    rwa [ENNReal.toReal_add (measure_ne_top μ E1) (measure_ne_top μ E2)] at h1
  have hQ0_le : ‖effQ0 hl c L i‖ ≤ Mbar := hsel.1.2.2.2.2.2.2.2.2.2
  have hn0_pos : 0 < 2 ^ L.N i / effJ0 hl c L i :=
    Nat.div_pos (Nat.le_of_dvd (Nat.two_pow_pos _) (effJ0_dvd hl c L i)) (effJ0_pos hl c L i)
  have hJ0_le : (effJ0 hl c L i : ℝ) ≤ (D i : ℝ) ^ (1 / 64 : ℝ) := by
    have hJ1 : (1 : ℝ) ≤ (effJ hl c L i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (effJ_pos hl c L i)
    nlinarith [hKi]
  have hn0_ge : (D i : ℝ) ^ (63 / 64 : ℝ) ≤ ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) := by
    have hmul : (effJ0 hl c L i : ℝ) * ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) = (D i : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (effJ0_dvd hl c L i)
    have hJ0p : (0 : ℝ) < (effJ0 hl c L i : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
    rw [show ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) = (D i : ℝ) / (effJ0 hl c L i : ℝ) by
      field_simp [hJ0p.ne']; linarith]
    have hsplit : (D i : ℝ) ^ (63 / 64 : ℝ) = (D i : ℝ) / (D i : ℝ) ^ (1 / 64 : ℝ) := by
      rw [eq_div_iff (by positivity), ← Real.rpow_add hD0]; norm_num
    rw [hsplit]; exact div_le_div_of_nonneg_left hD0.le hJ0p hJ0_le
  have hE2_le : (μ E2).toReal ≤ 8 * (D i : ℝ) * Real.exp (-cExp * (D i : ℝ) ^ (1 / 2 : ℝ)) := by
    refine (factoryMeasure_pureHaar_compl_le hl hD2
      (physicalInterchangeRate_nonneg (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
      (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i))
      (fun perm U₀ => pureCellConcEvent (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i)
        perm (effQ0 hl c L i) ((D i : ℝ) ^ (-(3 / 8 : ℝ))) U₀)
      (by positivity) fun perm => ?_)
    have hc0 := pureCellConcEvent_compl_prob_le published (Nat.two_pow_pos (L.N i))
      (effJ0_pos hl c L i) (effJ_pos hl c L i) hn0_pos (effJ0_dvd hl c L i) perm hMbar_ge1 hQ0_le
      (Real.rpow_pos_of_pos hD0 (-(3 / 8 : ℝ)))
    refine hc0.trans ?_
    have hKcard : (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) ≤ (D i : ℝ) ^ (1 / 64 : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]; exact hKi
    have hK46 : (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) ^ 4 +
        (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) ^ 6 ≤ 2 * (D i : ℝ) := by
      have h4 : (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) ^ 4 ≤ (D i : ℝ) := by
        calc _ ≤ ((D i : ℝ) ^ (1 / 64 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKcard 4
          _ = (D i : ℝ) ^ (4 / 64 : ℝ) := by rw [← Real.rpow_mul_natCast hD0.le]; norm_num
          _ ≤ (D i : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          _ = (D i : ℝ) := Real.rpow_one _
      have h6 : (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) ^ 6 ≤ (D i : ℝ) := by
        calc _ ≤ ((D i : ℝ) ^ (1 / 64 : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKcard 6
          _ = (D i : ℝ) ^ (6 / 64 : ℝ) := by rw [← Real.rpow_mul_natCast hD0.le]; norm_num
          _ ≤ (D i : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          _ = (D i : ℝ) := Real.rpow_one _
      linarith
    have hexp_arg : (D i : ℝ) ^ (1 / 2 : ℝ) ≤
        (D i : ℝ) * ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) * ((D i : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2 := by
      rw [← Real.rpow_mul_natCast hD0.le]
      have h1 : (D i : ℝ) * (D i : ℝ) ^ (63 / 64 : ℝ) * (D i : ℝ) ^ (-(3 / 8 : ℝ) * (2 : ℕ)) =
          (D i : ℝ) ^ (79 / 64 : ℝ) := by
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (D i : ℝ)]
        rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]; norm_num
      have h2 : (D i : ℝ) ^ (1 / 2 : ℝ) ≤ (D i : ℝ) ^ (79 / 64 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      exact h2.trans (h1 ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn0_ge hD0.le) (by positivity))
    calc 4 * ((Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) ^ 4 +
            (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) ^ 6) *
          Real.exp (-((D i : ℝ) * ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) *
            ((D i : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2) / (3456 * Mbar ^ 12))
        ≤ 4 * (2 * (D i : ℝ)) * Real.exp (-cExp * (D i : ℝ) ^ (1 / 2 : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hK46 (by norm_num)) (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le (by positivity)
          rw [div_eq_mul_inv, show -((D i : ℝ) * ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) *
              ((D i : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2) * (3456 * Mbar ^ 12)⁻¹ =
              -cExp * ((D i : ℝ) * ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) * ((D i : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2) by
            dsimp only [cExp]; ring]
          nlinarith [mul_le_mul_of_nonneg_left hexp_arg hcExp.le]
      _ = 8 * (D i : ℝ) * Real.exp (-cExp * (D i : ℝ) ^ (1 / 2 : ℝ)) := by ring
  have hmul := mul_le_mul_of_nonneg_left (hunion.trans (add_le_add le_rfl hE2_le)) (by positivity : 0 ≤ (D i : ℝ) ^ r)
  have hpow : (D i : ℝ) ^ r * (8 * (D i : ℝ) * Real.exp (-cExp * (D i : ℝ) ^ (1 / 2 : ℝ))) =
      8 * (D i : ℝ) ^ (r + 1) * Real.exp (-cExp * (D i : ℝ) ^ (1 / 2 : ℝ)) := by rw [pow_succ]; ring
  dsimp only [μ, E0, E1, E2, Mbar, A_star, G_star, D] at hmul hpow ⊢
  linarith

theorem gapLen_sum_add_card {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V) :
    V.card + ∑ s : Fin V.card, gapLen V s = k + 1 := by
  have hk : 0 < k + 1 := Nat.succ_pos k
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  have hstart0 : gapStart V ⟨0, hpos⟩ = 0 := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr h0)
    have hle : outerIdx V ⟨0, hpos⟩ ≤ outerIdx V (j.cast (outerSorted_length V)) := by
      rcases eq_or_lt_of_le (Nat.zero_le j.val) with heq | hlt
      · exact le_of_eq (congrArg (outerIdx V) (Fin.ext heq))
      · exact (outerIdx_strictMono V (show (⟨0, hpos⟩ : Fin V.card) < j.cast (outerSorted_length V) from hlt)).le
    have hj_eq : outerIdx V (j.cast (outerSorted_length V)) = ⟨0, hk⟩ := by simpa [outerIdx] using hj
    rw [hj_eq] at hle; exact Nat.eq_zero_of_le_zero hle
  have htel : ∀ m (hm : m ≤ V.card),
      ∑ s : Fin m, (gapLen V ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ + 1) =
        (if hlt : m < V.card then (outerIdx V ⟨m, hlt⟩).val else k + 1) - gapStart V ⟨0, hpos⟩ := by
    intro m; induction m with
    | zero => intro _; simp [hpos, gapStart]
    | succ m ih =>
      intro hm; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm)]
      have hm_lt : m < V.card := Nat.lt_of_succ_le hm
      rw [dif_pos hm_lt]
      have hgl : gapLen V ⟨m, hm_lt⟩ + 1 = gapEnd V ⟨m, hm_lt⟩ - gapStart V ⟨m, hm_lt⟩ := by
        have := gapStart_lt_gapEnd V ⟨m, hm_lt⟩; unfold gapLen; omega
      rw [hgl, hstart0, Nat.sub_zero, Nat.sub_zero]
      have hge := (gapStart_lt_gapEnd V ⟨m, hm_lt⟩).le
      unfold gapStart gapEnd at hge ⊢
      by_cases h1 : m + 1 < V.card <;> simp only [h1, ↓reduceDIte] at hge ⊢ <;> omega
  have hfull := htel V.card le_rfl
  rw [dif_neg (lt_irrefl _), hstart0, Nat.sub_zero, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, smul_eq_mul, mul_one] at hfull
  have hfull' : (∑ s : Fin V.card, gapLen V s) + V.card = k + 1 := by simpa only [Fin.eta] using hfull
  omega

theorem cactusBlocks_length_le_n : ∀ {n : ℕ} (T : RootedCactus n), (cactusBlocks T).length ≤ n
  | 0, .empty => by simp [cactusBlocks]
  | k + 1, .node V h0 children => by
      simp only [cactusBlocks, List.length_cons, List.length_flatMap]
      have hsum : (List.map (fun s : Fin V.card =>
            (if 0 < gapLen V s then List.map (fun B => List.map (gapEmbed V s) B) (cactusBlocks (children s)) else []).length)
            (List.finRange V.card)).sum ≤ ∑ s : Fin V.card, gapLen V s := by
        rw [← Fin.sum_univ_def]
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · rw [List.length_map]; exact cactusBlocks_length_le_n (children s)
        · exact Nat.zero_le _
      have hpart := gapLen_sum_add_card V h0
      have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨_, h0⟩
      omega

theorem krewerasCount_le_n : ∀ {n : ℕ} (T : RootedCactus n), krewerasCount T ≤ n
  | 0, .empty => by simp [krewerasCount]
  | k + 1, .node V h0 children => by
      rw [krewerasCount]
      have hterm : ∀ s : Fin V.card,
          (if 0 < gapLen V s then krewerasCount (children s) else 1) ≤ gapLen V s + 1 := fun s => by
        split_ifs
        · exact (krewerasCount_le_n (children s)).trans (Nat.le_succ _)
        · omega
      have hsum := (Finset.sum_le_sum fun s _ => hterm s).trans_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one])
      have hpart := gapLen_sum_add_card V h0
      omega

theorem krewerasBlocks_length_le_n : ∀ {n : ℕ} (c : RootedCactus n), (krewerasBlocks c).length ≤ n
  | 0, .empty => by simp [krewerasBlocks]
  | k + 1, c => by
      have hbl : krewerasBlocks c = krewerasBlocksCore c ++ [rightSpineSet c] := rfl
      rw [hbl, List.length_append, List.length_singleton, (krewerasBlocksCore_spec c).2.1]
      exact krewerasCount_le_n c

/-- Universal occupancy-stability comparison for `geodesicWordMean` at arbitrary word length `k + 1`. -/
theorem geodesicWordMean_sub_nBar_le {k D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hD_eq : D = J₀ * (D / J₀))
    {nCell nBar : Fin J₀ × Fin J → ℝ} {m : List (Fin J₀) → ℂ} {M εOcc : ℝ}
    (hM1 : 1 ≤ M) (hε0 : 0 ≤ εOcc)
    (hpa_nn : ∀ u, 0 ≤ nCell u / (D : ℝ)) (hpa_le : ∀ u, nCell u / (D : ℝ) ≤ 1)
    (hpb_nn : ∀ u, 0 ≤ nBar u / (D : ℝ)) (hpb_le : ∀ u, nBar u / (D : ℝ) ≤ 1)
    (hp_diff : ∀ u, |nCell u / (D : ℝ) - nBar u / (D : ℝ)| ≤ εOcc)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_bd : ∀ r : ℕ, r ≤ k + 1 → ∀ α : Fin r → Fin J₀, ‖normCumulantArray J₀ m r α‖ ≤ M)
    (xs : Fin (k + 1) → Fin J₀ × Fin J) :
    ‖geodesicWordMean (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) -
      geodesicWordMean (D / J₀) nBar m (List.ofFn fun i => WordFactor.joint (xs i))‖ ≤
      (Fintype.card (RootedCactus (k + 1)) : ℝ) * ((k + 1 : ℝ) * M ^ (k + 1) * εOcc) := by
  rw [geodesicWordMean_eq_cactus_sum hJ₀ hD_eq nCell m hm_cyc xs,
    geodesicWordMean_eq_cactus_sum hJ₀ hD_eq nBar m hm_cyc xs, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hM0 : 0 ≤ M := by linarith
  have hkw_le1 : ∀ (p : Fin J₀ × Fin J → ℝ), (∀ u, 0 ≤ p u) → (∀ u, p u ≤ 1) →
      ∀ B : Finset (Fin (k + 1)), ‖krewerasBlockWeight p xs B‖ ≤ 1 := fun p hnn hle B => by
    by_cases hne : B.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne; rw [krewerasBlockWeight_const_eq p xs i₀ hi₀]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (hnn _)]; exact hle _
      · simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold krewerasBlockWeight; simp
  have hkw_diff : ∀ B : Finset (Fin (k + 1)),
      ‖krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B -
       krewerasBlockWeight (fun u => nBar u / (D : ℝ)) xs B‖ ≤ εOcc := fun B => by
    by_cases hne : B.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      rw [krewerasBlockWeight_const_eq _ xs i₀ hi₀, krewerasBlockWeight_const_eq _ xs i₀ hi₀]
      split_ifs
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hp_diff _
      · simp [hε0]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold krewerasBlockWeight; simp [hε0]
  have hprod_diff : ∀ (L : List (Finset (Fin (k + 1)))),
      ‖(L.map fun B => krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B).prod -
       (L.map fun B => krewerasBlockWeight (fun u => nBar u / (D : ℝ)) xs B).prod‖ ≤ (L.length : ℝ) * εOcc ∧
      ‖(L.map fun B => krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B).prod‖ ≤ 1 := by
    intro L; induction L with
    | nil => simp
    | cons B tl ih =>
      obtain ⟨id, ia⟩ := ih
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      let a := krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B
      let b := krewerasBlockWeight (fun u => nBar u / (D : ℝ)) xs B
      let Pa := (tl.map fun B' => krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B').prod
      let Pb := (tl.map fun B' => krewerasBlockWeight (fun u => nBar u / (D : ℝ)) xs B').prod
      refine ⟨?_, ?_⟩
      · have hsp : a * Pa - b * Pb = (a - b) * Pa + b * (Pa - Pb) := by ring
        change ‖a * Pa - b * Pb‖ ≤ _; rw [hsp]
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        linarith [mul_le_mul (hkw_diff B) ia (norm_nonneg _) hε0,
          mul_le_mul (hkw_le1 _ hpb_nn hpb_le B) id (norm_nonneg _) zero_le_one]
      · change ‖a * Pa‖ ≤ 1; rw [norm_mul]
        exact (mul_le_mul (hkw_le1 _ hpa_nn hpa_le B) ia (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hcp_bd : ∀ T : RootedCactus (k + 1), ‖cumulantProd J₀ m T (fun i => (xs i).1)‖ ≤ M ^ (k + 1) := fun T => by
    rw [cumulantProd_eq_listProd]; unfold cumulantListProd
    have hL : ∀ L : List (List (Fin (k + 1))), (∀ B ∈ L, B.length ≤ k + 1) →
        ‖(L.map fun B => normCumulantArray J₀ m B.length (fun i => (xs (B.get i)).1)).prod‖ ≤ M ^ L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons B tl ih =>
        intro hlen; simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        rw [norm_mul, mul_comm (M ^ tl.length)]
        exact mul_le_mul (hm_bd B.length (hlen B List.mem_cons_self) _)
          (ih fun B' hB' => hlen B' (List.mem_cons_of_mem _ hB')) (norm_nonneg _) hM0
    exact (hL (cactusBlocks T) (cactusBlocks_length_le T)).trans (pow_le_pow_right₀ hM1 (cactusBlocks_length_le_n T))
  refine (Finset.sum_le_sum fun T _ => ?_).trans (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [← mul_sub, norm_mul]
  have hpd := (hprod_diff (krewerasBlocks T)).1.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast krewerasBlocks_length_le_n T : ((krewerasBlocks T).length : ℝ) ≤ (k + 1 : ℝ)) hε0)
  exact (mul_le_mul (hcp_bd T) hpd (norm_nonneg _) (by positivity)).trans_eq (by ring)

end EffScheduleAsymptotics

/-! ### Section 2: Model-to-Native Convergence on the Selected Law -/

section ModelToNativeEff

/-- Helper: extract degree-`r` cumulant discrepancy against `nativeCumulantCellAvg` from `selectedEpsilonTotal`
(for `1 ≤ r ≤ 6`), via `normCumulantArray_native_eq_cellAvg_le_six`. -/
theorem eff_cumulant_disc_le_selectedEpsilonTotal {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) :
    ∀ᶠ i in atTop,
      ∀ r ∈ Finset.Icc 1 6,
        projEntryNorm (fun αs : Fin r → Fin (effJ0 hl c L i) =>
          normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) r αs -
          nativeCumulantCellAvg hl (effJ0_pos hl c L i) r αs) ≤ selectedEpsilonTotal hl L i := by
  filter_upwards [eff_eq_selected_eventually hl hc L, prefixReady_eventually hl hc L] with i heff hpr
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hr6 : r ≤ 6 := (Finset.mem_Icc.mp hr).2
  have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hJ₀₁ : 0 < J₀₁) (hJ₀₂ : 0 < J₀₂)
      (hd1 : J₀₁ ∣ 2 ^ L.N i) (hd2 : J₀₂ ∣ 2 ^ L.N i),
      projEntryNorm (fun αs : Fin r → Fin J₀₂ =>
        normCumulantArray J₀₂ (coarseMoment hd2 (selectedQ0 hl c L i)) r αs -
        nativeCumulantCellAvg hl hJ₀₂ r αs) ≤ selectedEpsilonTotal hl L i →
      projEntryNorm (fun αs : Fin r → Fin J₀₁ =>
        normCumulantArray J₀₁ (coarseMoment hd1 (effQ0 hl c L i)) r αs -
        nativeCumulantCellAvg hl hJ₀₁ r αs) ≤ selectedEpsilonTotal hl L i := by
    intro J₀₁ J₀₂ h1 _ _ _ _ h; subst h1; exact h
  refine hgen heff.2.1 (effJ0_pos hl c L i) (Nat.two_pow_pos _) (effJ0_dvd hl c L i)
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
      intro D₁ D₂ h _ _ _; subst h; rfl
    exact hre (Quenched.dimension (L.N i)) hdiv_sel hdiv2 _
  have hfun_eq : (fun αs : Fin r → Fin (2 ^ selectedStage hl L i) =>
        normCumulantArray (2 ^ selectedStage hl L i) (coarseMoment hdiv2 (selectedQ0 hl c L i)) r αs -
        nativeCumulantCellAvg hl (Nat.two_pow_pos (selectedStage hl L i)) r αs) =
      (fun αs : Fin r → Fin (2 ^ selectedStage hl L i) =>
        normCumulantArray (2 ^ selectedStage hl L i)
          (coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i)))) r αs -
        normCumulantArray (2 ^ selectedStage hl L i)
          (nativeCoarseMoment hl (Nat.two_pow_pos (selectedStage hl L i))) r αs) := by
    funext αs
    rw [hm_eq, normCumulantArray_native_eq_cellAvg_le_six hl (Nat.two_pow_pos _) hr6 αs]
  rw [hfun_eq]
  have hle_disc : projEntryNorm (fun αs : Fin r → Fin (2 ^ selectedStage hl L i) =>
        normCumulantArray (2 ^ selectedStage hl L i)
          (coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i)))) r αs -
        normCumulantArray (2 ^ selectedStage hl L i)
          (nativeCoarseMoment hl (Nat.two_pow_pos (selectedStage hl L i))) r αs) ≤
      coarseArrayDiscrepancy (2 ^ selectedStage hl L i)
        (coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))))
        (nativeCoarseMoment hl (Nat.two_pow_pos (selectedStage hl L i))) := by
    have hr12 : r ∈ Finset.Icc 1 coarseCensusMaxDeg := by
      rw [Finset.mem_Icc]; unfold coarseCensusMaxDeg; omega
    unfold coarseArrayDiscrepancy
    have hsingle := Finset.single_le_sum
      (f := fun k =>
        projEntryNorm (fun αs : Fin k → Fin (2 ^ selectedStage hl L i) =>
          normMomentArray (2 ^ selectedStage hl L i) (coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i)))) k αs -
          normMomentArray (2 ^ selectedStage hl L i) (nativeCoarseMoment hl (Nat.two_pow_pos _)) k αs) +
        projEntryNorm (fun αs : Fin k → Fin (2 ^ selectedStage hl L i) =>
          normCumulantArray (2 ^ selectedStage hl L i) (coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i)))) k αs -
          normCumulantArray (2 ^ selectedStage hl L i) (nativeCoarseMoment hl (Nat.two_pow_pos _)) k αs) +
        ((allRootedCacti k).map fun T =>
          projEntryNorm (fun αs : Fin k → Fin (2 ^ selectedStage hl L i) =>
            cactusArrayVal (2 ^ selectedStage hl L i) (coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i)))) T αs -
            cactusArrayVal (2 ^ selectedStage hl L i) (nativeCoarseMoment hl (Nat.two_pow_pos _)) T αs)).sum)
      (fun k _ => add_nonneg (add_nonneg (projEntryNorm_nonneg _) (projEntryNorm_nonneg _))
        (List.sum_nonneg fun x hx => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx; exact projEntryNorm_nonneg _)) hr12
    have h1 := projEntryNorm_nonneg (fun αs : Fin r → Fin (2 ^ selectedStage hl L i) =>
      normMomentArray (2 ^ selectedStage hl L i) (coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i)))) r αs -
      normMomentArray (2 ^ selectedStage hl L i) (nativeCoarseMoment hl (Nat.two_pow_pos _)) r αs)
    have h3 : 0 ≤ ((allRootedCacti r).map fun T =>
        projEntryNorm (fun αs : Fin r → Fin (2 ^ selectedStage hl L i) =>
          cactusArrayVal (2 ^ selectedStage hl L i) (coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i)))) T αs -
          cactusArrayVal (2 ^ selectedStage hl L i) (nativeCoarseMoment hl (Nat.two_pow_pos _)) T αs)).sum :=
      List.sum_nonneg fun x hx => by obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx; exact projEntryNorm_nonneg _
    linarith
  refine hle_disc.trans ?_
  unfold selectedEpsilonTotal; dsimp only; rw [dif_pos hdiv_sel]
  exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

/-- Zero-order model-to-native `H^s` convergence on `(effMeanCount, effQ0)`. -/
theorem modelFourCycleObs_eff_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun i =>
      hsNorm s (modelFourCycleObs hl (D := 2 ^ L.N i) (effJ_pos hl c L i)
        (effMeanCount hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) (hSeq i) -
        nativeFourCycleTarget hl (hSeq i) 0).val) atTop (𝓝 0) := by
  obtain ⟨C_s, hCs_pos, hmod⟩ := modelFourCycleObs_sub_native_hs_le hl s
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hlim_eps : Tendsto (fun i => (effTheta hl c L i)⁻¹ ^ (4 * s + 11) * selectedEpsilonTotal hl L i) atTop (𝓝 0) :=
    (selectedEpsilonTotal_flat hl L (4 * s + 11)).congr' (by
      filter_upwards [eff_eq_selected_eventually hl hc L] with i heff; rw [heff.2.2.2.1])
  have hlim_tau := eff_inv_theta_pow_mul_inv_tau_tendsto_zero hl hc L (4 * s + 11)
  have hlim_θ := eff_theta_tendsto_zero hl hc L
  have hlim_pm := sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub (4 * s + 18) 0 0 (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlim_df := sublog_poly_mul_dFine_tendsto_zero hl hc L hSeq hsub (4 * s + 18)
  have hlim_n0 := sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub (4 * s + 18) 2 0 (show (0 : ℝ) < 2 by norm_num)
  have hlim_tot : Tendsto (fun i =>
      C_s * (2 * ((effTheta hl c L i)⁻¹ ^ (4 * s + 11) * selectedEpsilonTotal hl L i) +
        (effTheta hl c L i)⁻¹ ^ (4 * s + 11) * (effTau hl c L i)⁻¹ + effTheta hl c L i +
        2 * (((hSeq i : ℝ) + 1) ^ (4 * s + 18) * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 0 *
            (effTheta hl c L i)⁻¹ ^ 0 * (D i : ℝ) ^ (-(1 / 2 : ℝ)) +
          ((hSeq i : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl (effJ_pos hl c L i) +
          ((hSeq i : ℝ) + 1) ^ (4 * s + 18) * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 *
            (effTheta hl c L i)⁻¹ ^ 0 * (D i : ℝ) ^ (-(2 : ℝ))))) atTop (𝓝 0) := by
    have h := ((((hlim_eps.const_mul 2).add hlim_tau).add hlim_θ).add
      (((hlim_pm.add hlim_df).add hlim_n0).const_mul 2)).const_mul C_s
    simpa only [mul_zero, add_zero] using h
  refine squeeze_zero' (Eventually.of_forall fun _ => hsNorm_nonneg s _) ?_ hlim_tot
  filter_upwards [eff_eq_selected_eventually hl hc L, selectedQ0_refAdmitted_eventually hl hc L,
    eff_cumulant_disc_le_selectedEpsilonTotal hl hc L, eff_deltaPM_le_rpow_eventually hl hc L,
    (selectedEpsilonTotal_tendsto_zero hl L).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (4 : ℝ))] with i heff hsel hdisc hpm hε1 hD4
  have hDpos : 0 < (D i : ℝ) := by linarith
  have hDnat : 0 < 2 ^ L.N i := Nat.two_pow_pos (L.N i)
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
  have hcal : CoarseBlockCalibrated (effJ0_dvd hl c L i) (effQ0 hl c L i) := by
    obtain ⟨hdiv_s, hcal_s⟩ := hsel.2
    have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hd1 : J₀₁ ∣ 2 ^ L.N i) (hd2 : J₀₂ ∣ 2 ^ L.N i),
        CoarseBlockCalibrated hd2 (selectedQ0 hl c L i) → CoarseBlockCalibrated hd1 (effQ0 hl c L i) := by
      intro _ _ h1 _ _ h; subst h1; exact h
    exact hgen heff.2.1 (effJ0_dvd hl c L i) hdiv_s hcal_s
  have h12 := coarseBlockCalibrated_cumulant1_and_2 hDnat (effJ0_pos hl c L i) (effJ0_dvd hl c L i) hcal
  have hm_cyc : ∀ (a : Fin (effJ0 hl c L i)) (l : List (Fin (effJ0 hl c L i))),
      coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i) (a :: l) =
      coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i) (l ++ [a]) :=
    coarseMoment_cyclic (effJ0_dvd hl c L i) (effQ0 hl c L i)
  have hbd := hmod hDnat (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i)
    hτ1 hb0 hθ1 (effMeanCount hl c L i)
    (fun u => interchangeMeanCount_nonneg _ _ _ u)
    (fun a => interchangeMeanCount_fine_marginal hDnat (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (effJ0_dvd hl c L i) (effJ_dvd hl c L i) _ a)
    (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) hm_cyc h12.1 h12.2 (hSeq i)
  refine hbd.trans ?_
  rw [hθ_eq, show (effTheta hl c L i) ^ (-(4 * (s : ℤ) + 11)) = (effTheta hl c L i)⁻¹ ^ (4 * s + 11) by
    have he : -(4 * (s : ℤ) + 11) = -((4 * s + 11 : ℕ) : ℤ) := by push_cast; ring
    rw [he, _root_.zpow_neg, zpow_natCast, inv_pow]]
  have hε4 : projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
      nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) ≤ selectedEpsilonTotal hl L i :=
    hdisc 4 (by simp)
  have hd0_le : coarseMeshDiam hl (effJ0_pos hl c L i) ^ 2 ≤ selectedEpsilonTotal hl L i := by
    have hJ0_ge1 : (1 : ℝ) ≤ (effJ0 hl c L i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (effJ0_pos hl c L i)
    have hd0_eq : (effJ0 hl c L i : ℝ) * coarseMeshDiam hl (effJ0_pos hl c L i) ^ 2 =
        ((2 ^ selectedStage hl L i : ℕ) : ℝ) * coarseMeshDiam hl (Nat.two_pow_pos (selectedStage hl L i)) ^ 2 := by
      have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hJ₀₁ : 0 < J₀₁) (hJ₀₂ : 0 < J₀₂),
          (J₀₁ : ℝ) * coarseMeshDiam hl hJ₀₁ ^ 2 = (J₀₂ : ℝ) * coarseMeshDiam hl hJ₀₂ ^ 2 := by
        intro _ _ h1 _ _; subst h1; rfl
      exact hgen heff.2.1 (effJ0_pos hl c L i) (Nat.two_pow_pos _)
    have h1 : coarseMeshDiam hl (effJ0_pos hl c L i) ^ 2 ≤
        (effJ0 hl c L i : ℝ) * coarseMeshDiam hl (effJ0_pos hl c L i) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hJ0_ge1
    refine h1.trans (hd0_eq ▸ ?_)
    unfold selectedEpsilonTotal; exact (le_max_right _ _).trans (le_max_left _ _)
  have hn0_inv : (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 * (D i : ℝ) ^ (-(2 : ℝ)) := by
    have hmul : (effJ0 hl c L i : ℝ) * ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) = (D i : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (effJ0_dvd hl c L i)
    have hJ0p : (0 : ℝ) < (effJ0 hl c L i : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
    have hJ1 : (1 : ℝ) ≤ (effJ hl c L i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (effJ_pos hl c L i)
    have hn0_eq : ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) = (D i : ℝ) / (effJ0 hl c L i : ℝ) := by
      field_simp [hJ0p.ne']; linarith
    rw [hn0_eq, div_pow, inv_div, Real.rpow_neg hDpos.le, show (D i : ℝ) ^ (2 : ℝ) = (D i : ℝ) ^ (2 : ℕ) by norm_cast]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ hJ0p.le (le_mul_of_one_le_right hJ0p.le hJ1) 2
  have h1e4 : 1 + projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
      nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) ≤ 2 := by linarith
  refine mul_le_mul_of_nonneg_left ?_ hCs_pos.le
  simp only [pow_zero, mul_one]
  have hterm1 : (effTheta hl c L i)⁻¹ ^ (4 * s + 11) *
        (projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
          normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
          nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) +
          coarseMeshDiam hl (effJ0_pos hl c L i) ^ 2 + (effTau hl c L i)⁻¹) ≤
      2 * ((effTheta hl c L i)⁻¹ ^ (4 * s + 11) * selectedEpsilonTotal hl L i) +
        (effTheta hl c L i)⁻¹ ^ (4 * s + 11) * (effTau hl c L i)⁻¹ := by
    have hnn : 0 ≤ (effTheta hl c L i)⁻¹ ^ (4 * s + 11) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hε4 hd0_le) hnn]
  have hterm2 : ((hSeq i : ℝ) + 1) ^ (4 * s + 18) *
        (1 + projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
          normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
          nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs)) *
        ((∑ u, |effMeanCount hl c L i u / (D i : ℝ) -
          wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (effTau hl c L i) (effB hl c L i) u|) +
          coarseMeshDiam hl (effJ_pos hl c L i) + (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2)⁻¹) ≤
      2 * (((hSeq i : ℝ) + 1) ^ (4 * s + 18) * (D i : ℝ) ^ (-(1 / 2 : ℝ)) +
        ((hSeq i : ℝ) + 1) ^ (4 * s + 18) * coarseMeshDiam hl (effJ_pos hl c L i) +
        ((hSeq i : ℝ) + 1) ^ (4 * s + 18) * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 *
          (D i : ℝ) ^ (-(2 : ℝ))) := by
    have hsum_le : (∑ u, |effMeanCount hl c L i u / (D i : ℝ) -
          wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (effTau hl c L i) (effB hl c L i) u|) +
          coarseMeshDiam hl (effJ_pos hl c L i) + (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2)⁻¹ ≤
        (D i : ℝ) ^ (-(1 / 2 : ℝ)) + coarseMeshDiam hl (effJ_pos hl c L i) +
          ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 * (D i : ℝ) ^ (-(2 : ℝ)) := by
      linarith [hpm, hn0_inv]
    have hsum_nn : 0 ≤ (∑ u, |effMeanCount hl c L i u / (D i : ℝ) -
          wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (effTau hl c L i) (effB hl c L i) u|) +
          coarseMeshDiam hl (effJ_pos hl c L i) + (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2)⁻¹ :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (coarseMeshDiam_nonneg hl _)) (by positivity)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left h1e4 (by positivity : 0 ≤ ((hSeq i : ℝ) + 1) ^ (4 * s + 18)))
      hsum_le hsum_nn (by positivity)
    linarith
  linarith

/-- First-derivative model-to-native `HsOp` convergence on `(effMeanCount, effQ0)`. -/
theorem modelDerivHsOp_eff_sub_cyclicTOpHs_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (L : ComplexLaboratory lam) (s : ℕ) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun i =>
      ‖modelDerivHsOp hl (D := 2 ^ L.N i) (effJ_pos hl c L i)
        (effMeanCount hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) s (hSeq i) -
        cyclicTOpHs hl s (hSeq i) (effTheta hl c L i)‖) atTop (𝓝 0) := by
  obtain ⟨C_op, hCop_pos, hop⟩ := modelDerivHsOp_sub_cyclicTOpHs_le hl s
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  have hlim_eps : Tendsto (fun i => (effTheta hl c L i)⁻¹ ^ (4 * s + 19) * selectedEpsilonTotal hl L i) atTop (𝓝 0) :=
    (selectedEpsilonTotal_flat hl L (4 * s + 19)).congr' (by
      filter_upwards [eff_eq_selected_eventually hl hc L] with i heff; rw [heff.2.2.2.1])
  have hlim_tau := eff_inv_theta_pow_mul_inv_tau_tendsto_zero hl hc L (4 * s + 19)
  have hlim_pm := sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub (4 * s + 37) 0 0 (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlim_df := sublog_poly_mul_dFine_tendsto_zero hl hc L hSeq hsub (4 * s + 37)
  have hlim_n0 := sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub (4 * s + 37) 2 0 (show (0 : ℝ) < 2 by norm_num)
  have hlim_J := sublog_poly_mul_inv_J_tendsto_zero hl hc L hSeq hsub (4 * s + 37) (show (0 : ℝ) < 1 by norm_num)
  have hlim_tot : Tendsto (fun i =>
      C_op * (5 * ((effTheta hl c L i)⁻¹ ^ (4 * s + 19) * selectedEpsilonTotal hl L i) +
        (effTheta hl c L i)⁻¹ ^ (4 * s + 19) * (effTau hl c L i)⁻¹ +
        4 * (((hSeq i : ℝ) + 1) ^ (4 * s + 37) * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 0 *
            (effTheta hl c L i)⁻¹ ^ 0 * (D i : ℝ) ^ (-(1 / 2 : ℝ)) +
          ((hSeq i : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl (effJ_pos hl c L i) +
          ((hSeq i : ℝ) + 1) ^ (4 * s + 37) * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 *
            (effTheta hl c L i)⁻¹ ^ 0 * (D i : ℝ) ^ (-(2 : ℝ)) +
          ((hSeq i : ℝ) + 1) ^ (4 * s + 37) * (effJ hl c L i : ℝ) ^ (-(1 : ℝ))))) atTop (𝓝 0) := by
    have h := (((hlim_eps.const_mul 5).add hlim_tau).add
      ((((hlim_pm.add hlim_df).add hlim_n0).add hlim_J).const_mul 4)).const_mul C_op
    simpa only [mul_zero, add_zero] using h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_tot
  filter_upwards [eff_eq_selected_eventually hl hc L, selectedQ0_refAdmitted_eventually hl hc L,
    eff_cumulant_disc_le_selectedEpsilonTotal hl hc L, eff_deltaPM_le_rpow_eventually hl hc L,
    (selectedEpsilonTotal_tendsto_zero hl L).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (4 : ℝ))] with i heff hsel hdisc hpm hε1 hD4
  have hDpos : 0 < (D i : ℝ) := by linarith
  have hDnat : 0 < 2 ^ L.N i := Nat.two_pow_pos (L.N i)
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
  have hcal : CoarseBlockCalibrated (effJ0_dvd hl c L i) (effQ0 hl c L i) := by
    obtain ⟨hdiv_s, hcal_s⟩ := hsel.2
    have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hd1 : J₀₁ ∣ 2 ^ L.N i) (hd2 : J₀₂ ∣ 2 ^ L.N i),
        CoarseBlockCalibrated hd2 (selectedQ0 hl c L i) → CoarseBlockCalibrated hd1 (effQ0 hl c L i) := by
      intro _ _ h1 _ _ h; subst h1; exact h
    exact hgen heff.2.1 (effJ0_dvd hl c L i) hdiv_s hcal_s
  have h12 := coarseBlockCalibrated_cumulant1_and_2 hDnat (effJ0_pos hl c L i) (effJ0_dvd hl c L i) hcal
  have hm2 : ∀ α β : Fin (effJ0 hl c L i),
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 2 ![α, β] =
        1 - if α = β then (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2 : ℂ)⁻¹ else 0 := fun α β => by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h12.2 ![α, β]
  have hm4_rev : ∀ α₀ α₁ α₂ α₃ : Fin (effJ0 hl c L i),
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 ![α₀, α₃, α₂, α₁] =
        star (normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 ![α₀, α₁, α₂, α₃]) :=
    normCumulantArray_herm_rev_four (effJ0_pos hl c L i) _ (coarseMoment_herm_rev (effJ0_dvd hl c L i) hcal.1)
      h12.1 (fun α β => by
        rw [hm2 β α, hm2 α β]
        by_cases h : α = β
        · rw [if_pos h.symm, if_pos h, star_sub, star_one, star_inv₀, Complex.star_def, ← Complex.ofReal_pow,
            Complex.conj_ofReal]
        · rw [if_neg (Ne.symm h), if_neg h, sub_zero, star_one])
  have hm_cyc_app : ∀ L₁ L₂ : List (Fin (effJ0 hl c L i)),
      coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i) (L₁ ++ L₂) =
      coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i) (L₂ ++ L₁) := by
    intro L₁; induction L₁ with
    | nil => intro L₂; simp
    | cons a t ih =>
      intro L₂
      rw [List.cons_append, coarseMoment_cyclic, List.append_assoc, ih]
      simp [List.append_assoc]
  have hbd := hop hDnat (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i)
    hτ1 hb0 hθ1 (effMeanCount hl c L i)
    (fun u => interchangeMeanCount_nonneg _ _ _ u)
    (interchangeMeanCount_sum (effJ0_pos hl c L i) (effJ_pos hl c L i) _)
    (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i))
    hm_cyc_app h12.1 hm2 hm4_rev (hSeq i)
  rw [hθ_eq] at hbd
  refine hbd.trans ?_
  rw [show (effTheta hl c L i) ^ (-(4 * (s : ℤ) + 19)) = (effTheta hl c L i)⁻¹ ^ (4 * s + 19) by
    have he : -(4 * (s : ℤ) + 19) = -((4 * s + 19 : ℕ) : ℤ) := by push_cast; ring
    rw [he, _root_.zpow_neg, zpow_natCast, inv_pow]]
  have hε3_eq : (fun αs : Fin 3 → Fin (effJ0 hl c L i) =>
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3 αs) =
    (fun αs : Fin 3 → Fin (effJ0 hl c L i) =>
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3 αs -
      nativeCumulantCellAvg hl (effJ0_pos hl c L i) 3 αs) := by
    funext αs
    have hnat3 : nativeCumulantCellAvg hl (effJ0_pos hl c L i) 3 αs = 0 := by
      rw [← normCumulantArray_native_eq_cellAvg_le_six hl (effJ0_pos hl c L i) (by omega) αs]
      exact (normCumulantArray_and_cactusArrayVal_native_odd hl (effJ0_pos hl c L i) 3 (by decide)).2 αs
    rw [hnat3, sub_zero]
  have hε3 : projEntryNorm (normCumulantArray (effJ0 hl c L i)
      (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3) ≤ selectedEpsilonTotal hl L i := by
    rw [show normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3 =
        fun αs => normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3 αs -
          nativeCumulantCellAvg hl (effJ0_pos hl c L i) 3 αs from hε3_eq]
    exact hdisc 3 (by simp)
  have hε4 : projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
      nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) ≤ selectedEpsilonTotal hl L i := hdisc 4 (by simp)
  have hε6 : projEntryNorm (fun αs : Fin 6 → Fin (effJ0 hl c L i) =>
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 6 αs -
      nativeCumulantCellAvg hl (effJ0_pos hl c L i) 6 αs) ≤ selectedEpsilonTotal hl L i := hdisc 6 (by simp)
  have hd0_le : coarseMeshDiam hl (effJ0_pos hl c L i) ≤ selectedEpsilonTotal hl L i := by
    have hd0_eq : coarseMeshDiam hl (effJ0_pos hl c L i) = coarseMeshDiam hl (Nat.two_pow_pos (selectedStage hl L i)) := by
      have hgen : ∀ {J₀₁ J₀₂ : ℕ} (h1 : J₀₁ = J₀₂) (hJ₀₁ : 0 < J₀₁) (hJ₀₂ : 0 < J₀₂),
          coarseMeshDiam hl hJ₀₁ = coarseMeshDiam hl hJ₀₂ := by intro _ _ h1 _ _; subst h1; rfl
      exact hgen heff.2.1 (effJ0_pos hl c L i) (Nat.two_pow_pos _)
    rw [hd0_eq]; unfold selectedEpsilonTotal
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hε3_sq : projEntryNorm (normCumulantArray (effJ0 hl c L i)
      (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3) ^ 2 ≤ selectedEpsilonTotal hl L i := by
    have hnn := projEntryNorm_nonneg (normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3)
    nlinarith [selectedEpsilonTotal_pos hl L i]
  have hε4_sq : projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
      nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) ^ 2 ≤ selectedEpsilonTotal hl L i := by
    have hnn := projEntryNorm_nonneg (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
      normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
      nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs)
    nlinarith [selectedEpsilonTotal_pos hl L i]
  have hn0_inv : (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 * (D i : ℝ) ^ (-(2 : ℝ)) := by
    have hmul : (effJ0 hl c L i : ℝ) * ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) = (D i : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (effJ0_dvd hl c L i)
    have hJ0p : (0 : ℝ) < (effJ0 hl c L i : ℝ) := Nat.cast_pos.mpr (effJ0_pos hl c L i)
    have hJ1 : (1 : ℝ) ≤ (effJ hl c L i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (effJ_pos hl c L i)
    have hn0_eq : ((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) = (D i : ℝ) / (effJ0 hl c L i : ℝ) := by
      field_simp [hJ0p.ne']; linarith
    rw [hn0_eq, div_pow, inv_div, Real.rpow_neg hDpos.le, show (D i : ℝ) ^ (2 : ℝ) = (D i : ℝ) ^ (2 : ℕ) by norm_cast]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ0p.le (le_mul_of_one_le_right hJ0p.le hJ1) 2) (by positivity)
  have hJinv : (effJ hl c L i : ℝ)⁻¹ = (effJ hl c L i : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]
  refine mul_le_mul_of_nonneg_left ?_ hCop_pos.le
  simp only [pow_zero, mul_one]
  have hslow_le : (effTheta hl c L i)⁻¹ ^ (4 * s + 19) *
        (projEntryNorm (normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3) ^ 2 +
         projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
           normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
           nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) +
         projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
           normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
           nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) ^ 2 +
         projEntryNorm (fun αs : Fin 6 → Fin (effJ0 hl c L i) =>
           normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 6 αs -
           nativeCumulantCellAvg hl (effJ0_pos hl c L i) 6 αs) +
         coarseMeshDiam hl (effJ0_pos hl c L i) + (effTau hl c L i)⁻¹) ≤
      5 * ((effTheta hl c L i)⁻¹ ^ (4 * s + 19) * selectedEpsilonTotal hl L i) +
        (effTheta hl c L i)⁻¹ ^ (4 * s + 19) * (effTau hl c L i)⁻¹ := by
    have hnn : 0 ≤ (effTheta hl c L i)⁻¹ ^ (4 * s + 19) := by positivity
    have h5 : projEntryNorm (normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3) ^ 2 +
         projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
           normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
           nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) +
         projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
           normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
           nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) ^ 2 +
         projEntryNorm (fun αs : Fin 6 → Fin (effJ0 hl c L i) =>
           normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 6 αs -
           nativeCumulantCellAvg hl (effJ0_pos hl c L i) 6 αs) +
         coarseMeshDiam hl (effJ0_pos hl c L i) ≤ 5 * selectedEpsilonTotal hl L i := by
      linarith [hε3_sq, hε4, hε4_sq, hε6, hd0_le]
    nlinarith [mul_le_mul_of_nonneg_left h5 hnn]
  have hfac_le : 1 + projEntryNorm (normCumulantArray (effJ0 hl c L i)
        (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3) ^ 2 +
      projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
        normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
        nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) ^ 2 +
      projEntryNorm (fun αs : Fin 6 → Fin (effJ0 hl c L i) =>
        normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 6 αs -
        nativeCumulantCellAvg hl (effJ0_pos hl c L i) 6 αs) ≤ 4 := by linarith
  have hfast_le : ((hSeq i : ℝ) + 1) ^ (4 * s + 37) *
        (1 + projEntryNorm (normCumulantArray (effJ0 hl c L i)
          (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 3) ^ 2 +
        projEntryNorm (fun αs : Fin 4 → Fin (effJ0 hl c L i) =>
          normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 4 αs -
          nativeCumulantCellAvg hl (effJ0_pos hl c L i) 4 αs) ^ 2 +
        projEntryNorm (fun αs : Fin 6 → Fin (effJ0 hl c L i) =>
          normCumulantArray (effJ0 hl c L i) (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i)) 6 αs -
          nativeCumulantCellAvg hl (effJ0_pos hl c L i) 6 αs)) *
        ((∑ u, |effMeanCount hl c L i u / (D i : ℝ) -
          wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (effTau hl c L i) (effB hl c L i) u|) +
          coarseMeshDiam hl (effJ_pos hl c L i) + (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2)⁻¹ +
          (effJ hl c L i : ℝ)⁻¹) ≤
      4 * (((hSeq i : ℝ) + 1) ^ (4 * s + 37) * (D i : ℝ) ^ (-(1 / 2 : ℝ)) +
        ((hSeq i : ℝ) + 1) ^ (4 * s + 37) * coarseMeshDiam hl (effJ_pos hl c L i) +
        ((hSeq i : ℝ) + 1) ^ (4 * s + 37) * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 *
          (D i : ℝ) ^ (-(2 : ℝ)) +
        ((hSeq i : ℝ) + 1) ^ (4 * s + 37) * (effJ hl c L i : ℝ) ^ (-(1 : ℝ))) := by
    have hsum_le : (∑ u, |effMeanCount hl c L i u / (D i : ℝ) -
          wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (effTau hl c L i) (effB hl c L i) u|) +
          coarseMeshDiam hl (effJ_pos hl c L i) + (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2)⁻¹ +
          (effJ hl c L i : ℝ)⁻¹ ≤
        (D i : ℝ) ^ (-(1 / 2 : ℝ)) + coarseMeshDiam hl (effJ_pos hl c L i) +
          ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 2 * (D i : ℝ) ^ (-(2 : ℝ)) +
          (effJ hl c L i : ℝ) ^ (-(1 : ℝ)) := by linarith [hpm, hn0_inv, hJinv]
    have hsum_nn : 0 ≤ (∑ u, |effMeanCount hl c L i u / (D i : ℝ) -
          wtPM_pos hl (effJ0_pos hl c L i) (effJ_pos hl c L i) (effTau hl c L i) (effB hl c L i) u|) +
          coarseMeshDiam hl (effJ_pos hl c L i) + (((2 ^ L.N i / effJ0 hl c L i : ℕ) : ℝ) ^ 2)⁻¹ +
          (effJ hl c L i : ℝ)⁻¹ :=
      add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (coarseMeshDiam_nonneg hl _)) (by positivity)) (by positivity)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hfac_le (by positivity : 0 ≤ ((hSeq i : ℝ) + 1) ^ (4 * s + 37)))
      hsum_le hsum_nn (by positivity)
    linarith
  linarith

end ModelToNativeEff

/-! ### Section 3: Cell-to-Model Zero-Order and First-Derivative Transfers -/

section CellToModelZeroAndDeriv1

def nativeGKernelUpper (lam : ℝ) : ℝ :=
  if hl : 0 < lam then (nativeG_chebRep hl).norm + 1 else 1

theorem nativeGKernelUpper_pos {lam : ℝ} (hl : 0 < lam) : 0 < nativeGKernelUpper lam := by
  unfold nativeGKernelUpper; rw [dif_pos hl]
  have hnn := (nativeG_chebRep hl).norm_nonneg (chebR_pos hl).le
  linarith

theorem nativeGKernel_le_upper {lam x y : ℝ} (hl : 0 < lam)
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeGKernel lam x y ≤ nativeGKernelUpper lam := by
  unfold nativeGKernelUpper; rw [dif_pos hl]
  let cG := nativeG_chebRep hl
  have hmem : ∀ r : Fin 2, ![x, y] r ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := fun r => by
    fin_cases r <;> assumption
  have hev := cG.eq_eval ![x, y] hmem
  change nativeGKernel lam (![x, y] 0) (![x, y] 1) ≤ cG.norm + 1
  rw [hev]
  have ha : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
  have hR1 : 1 ≤ chebR lam := (chebR_gt_one hl).le
  have hterm : ∀ α : Fin 2 → ℕ,
      |cG.coeff α * ∏ r : Fin 2, (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (![x, y] r / bohrRawRadius lam)| ≤
        |cG.coeff α| * chebR lam ^ (∑ r : Fin 2, α r) := fun α => by
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul (le_rfl) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
    calc ∏ r : Fin 2, |(Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (![x, y] r / bohrRawRadius lam)|
        ≤ ∏ _r : Fin 2, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun r _ =>
            abs_eval_T_real_le_one _ (by rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hmem r)
      _ = 1 := by simp
      _ ≤ chebR lam ^ (∑ r : Fin 2, α r) := one_le_pow₀ hR1
  have hsum : Summable (fun α : Fin 2 → ℕ =>
      cG.coeff α * ∏ r : Fin 2, (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (![x, y] r / bohrRawRadius lam)) :=
    Summable.of_abs (cG.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) hterm)
  have hle : ∑' α : Fin 2 → ℕ, cG.coeff α * ∏ r : Fin 2, (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (![x, y] r / bohrRawRadius lam) ≤
      cG.norm := by
    unfold ChebRep.norm
    have habs : |∑' α : Fin 2 → ℕ, cG.coeff α * ∏ r : Fin 2, (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (![x, y] r / bohrRawRadius lam)| ≤
        ∑' α : Fin 2 → ℕ, |cG.coeff α * ∏ r : Fin 2, (Polynomial.Chebyshev.T ℝ (α r : ℤ)).eval (![x, y] r / bohrRawRadius lam)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    exact (le_abs_self _).trans (habs.trans (Summable.tsum_le_tsum hterm hsum.abs cG.summable_weighted))
  linarith

theorem hsOp_norm_le_of_realInner4_le {s h : ℕ} (T : HsOp s h) {C : ℝ} (hC : 0 ≤ C)
    (hbil : ∀ χ ξ : HsHead s h,
      |realInner4 χ.toSub.val (T ξ).toSub.val| ≤ C * ‖χ‖ * ‖ξ‖) :
    ‖T‖ ≤ ((h : ℝ) + 1) ^ (8 * s) * C := by
  have hstd_le : ∀ m : HeadIdx4 h, stdWeight s m.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun m => by
    unfold stdWeight
    calc ∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ s
        ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
          have hi : m.val i ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
            (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
          exact pow_le_pow_left₀ (by positivity) (by have : (m.val i : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hi; linarith) s
      _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
  have hhs_le_l2 : ∀ v : HsHead s h, ‖v‖ ^ 2 ≤ ((h : ℝ) + 1) ^ (8 * s) * realInner4 v.toSub.val v.toSub.val := fun v => by
    rw [HsHead.norm_def, hsNorm, Real.sq_sqrt (hsNormSq_nonneg s _)]
    unfold hsNormSq realInner4; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hre : ((starRingEnd ℂ) (v.toSub.val m) * v.toSub.val m).re = ‖v.toSub.val m‖ ^ 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    have hsq : stdWeight s m.val ^ 2 ≤ ((h : ℝ) + 1) ^ (8 * s) := by
      calc stdWeight s m.val ^ 2 ≤ (((h : ℝ) + 1) ^ (4 * s)) ^ 2 := pow_le_pow_left₀ (stdWeight_pos s _).le (hstd_le m) 2
        _ = ((h : ℝ) + 1) ^ (8 * s) := by rw [← pow_mul]; congr 1; omega
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun ξ => ?_
  by_cases hT0 : T ξ = 0
  · rw [hT0, norm_zero]; positivity
  have hTp : 0 < ‖T ξ‖ := norm_pos_iff.mpr hT0
  have hsq : ‖T ξ‖ ^ 2 ≤ (((h : ℝ) + 1) ^ (8 * s) * C * ‖ξ‖) * ‖T ξ‖ := by
    have hb := (le_abs_self _).trans (hbil (T ξ) ξ)
    have h1 := (hhs_le_l2 (T ξ)).trans (mul_le_mul_of_nonneg_left hb (by positivity))
    linarith
  exact le_of_mul_le_mul_right (by rwa [← sq]) hTp

theorem norm_entry_le_schurMulCLM {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (c : C → C → ℂ) {u v : C} (hu : Nonempty (E u)) (hv : Nonempty (E v)) :
    ‖c u v‖ ≤ ‖schurMulCLM (E := E) c‖ := by
  obtain ⟨i₀⟩ := hu; obtain ⟨j₀⟩ := hv
  let p₀ : Σ a, E a := ⟨u, i₀⟩; let q₀ : Σ a, E a := ⟨v, j₀⟩
  let A : Matrix (Σ a, E a) (Σ a, E a) ℂ := fun p q => if p = p₀ ∧ q = q₀ then 1 else 0
  have hA_le : ‖A‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ a, E a) (n := Σ a, E a)).trans
        LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ a, E a) (n := Σ a, E a)).trans
          LinearMap.toContinuousLinearMap A) x‖ ^ 2 = ∑ p : Σ a, E a, ‖(A *ᵥ fun q => x q) p‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]; rfl
      rw [hlhs, EuclideanSpace.norm_sq_eq]
      have hsingle : ∀ p : Σ a, E a, ‖(A *ᵥ fun q => x q) p‖ ^ 2 = if p = p₀ then ‖x q₀‖ ^ 2 else 0 := fun p => by
        by_cases hp : p = p₀
        · rw [if_pos hp, Matrix.mulVec, dotProduct, Finset.sum_eq_single q₀]
          · simp [A, hp]
          · intro q _ hq; simp [A, hp, hq]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · rw [if_neg hp, Matrix.mulVec, dotProduct, Finset.sum_eq_zero fun q _ => by simp [A, hp],
            norm_zero, sq, mul_zero]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.single_le_sum (fun q _ => sq_nonneg (‖x q‖)) (Finset.mem_univ q₀)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hentry : ‖c u v‖ ≤ ‖schurMulCLM (E := E) c A‖ := by
    let M := schurMulCLM (E := E) c A
    let eq₀ : EuclideanSpace ℂ (Σ a, E a) := WithLp.toLp 2 (fun q => if q = q₀ then (1 : ℂ) else 0)
    have heq0_norm : ‖eq₀‖ = 1 := by
      have hsq : ‖eq₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have : ∀ q : Σ a, E a, ‖eq₀ q‖ ^ 2 = if q = q₀ then 1 else 0 := fun q => by
          change ‖if q = q₀ then (1 : ℂ) else 0‖ ^ 2 = _; split_ifs <;> simp
        simp [this]
      nlinarith [norm_nonneg eq₀]
    have hcomp : ‖M p₀ q₀‖ ≤ ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ a, E a) (n := Σ a, E a)).trans
        LinearMap.toContinuousLinearMap M) eq₀‖ := by
      have hsq : ‖M p₀ q₀‖ ^ 2 ≤ ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ a, E a) (n := Σ a, E a)).trans
          LinearMap.toContinuousLinearMap M) eq₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hval : (M *ᵥ fun q => eq₀ q) p₀ = M p₀ q₀ := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q₀]
          · simp [eq₀]
          · intro q _ hq; simp [eq₀, hq]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [← hval]
        exact Finset.single_le_sum (f := fun p : Σ a, E a => ‖(M *ᵥ fun q => eq₀ q) p‖ ^ 2)
          (fun p _ => sq_nonneg _) (Finset.mem_univ p₀)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have heq : M p₀ q₀ = c u v := by simp [M, schurMulCLM_apply, schurMul, A, p₀, q₀]
    rw [heq] at hcomp
    calc ‖c u v‖ ≤ ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Σ a, E a) (n := Σ a, E a)).trans
            LinearMap.toContinuousLinearMap M) eq₀‖ := hcomp
      _ ≤ ‖M‖ * ‖eq₀‖ := by rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.le_opNorm _ eq₀
      _ = ‖M‖ := by rw [heq0_norm, mul_one]
  exact hentry.trans (((schurMulCLM (E := E) c).le_opNorm A).trans (mul_le_of_le_one_right (norm_nonneg _) hA_le))

theorem norm_cellDressedTensor_le {lam : ℝ} (hl : 0 < lam) {J₀ J s h : ℕ} (hJ : 0 < J)
    (ξ : HeadIdx4 h → ℂ) (u w t v : Fin J₀ × Fin J) :
    ‖cellDressedTensor hl hJ ξ u w t v‖ ≤
      (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 8 * hsNorm s ξ := by
  unfold cellDressedTensor profileVal; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hG : |nativeGKernel lam (newCellRep hl hJ u.2) (newCellRep hl hJ w.2) *
      nativeGKernel lam (newCellRep hl hJ w.2) (newCellRep hl hJ t.2) *
      nativeGKernel lam (newCellRep hl hJ t.2) (newCellRep hl hJ v.2) *
      nativeGKernel lam (newCellRep hl hJ v.2) (newCellRep hl hJ u.2)| ≤ (nativeGKernelUpper lam) ^ 4 := by
    simp only [abs_mul]
    have hg : ∀ a b, |nativeGKernel lam (newCellRep hl hJ a) (newCellRep hl hJ b)| ≤ nativeGKernelUpper lam :=
      fun a b => by
        rw [abs_of_pos (nativeGKernel_pos hl (newCellRep_mem hl hJ a) (newCellRep_mem hl hJ b))]
        exact nativeGKernel_le_upper hl (newCellRep_mem hl hJ a) (newCellRep_mem hl hJ b)
    have hU : 0 ≤ nativeGKernelUpper lam := (nativeGKernelUpper_pos hl).le
    have h1 := mul_le_mul (mul_le_mul (mul_le_mul (hg u.2 w.2) (hg w.2 t.2) (abs_nonneg _) hU)
      (hg t.2 v.2) (abs_nonneg _) (by positivity)) (hg v.2 u.2) (abs_nonneg _) (by positivity)
    linarith [show nativeGKernelUpper lam * nativeGKernelUpper lam * nativeGKernelUpper lam * nativeGKernelUpper lam =
      nativeGKernelUpper lam ^ 4 by ring]
  have hcard : ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
    have hc : (Finset.univ : Finset (HeadIdx4 h)).card ≤ (h + 1) ^ 4 := by
      let f : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun m r =>
        ⟨m.val r, Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (f := fun j => m.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property))⟩
      calc (Finset.univ : Finset (HeadIdx4 h)).card
          ≤ Fintype.card (Fin 4 → Fin (h + 1)) := Fintype.card_le_of_injective f fun a b hab => by
            ext r; exact congrArg Fin.val (congrFun hab r)
        _ = (h + 1) ^ 4 := by simp
    exact_mod_cast hc
  have hsum_bd : ‖∑ m : HeadIdx4 h, ξ m * (orthoBasis4 lam m.val ![newCellRep hl hJ u.2, newCellRep hl hJ w.2,
        newCellRep hl hJ t.2, newCellRep hl hJ v.2] : ℂ)‖ ≤
      (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 8 * hsNorm s ξ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m : HeadIdx4 h,
        ‖ξ m * (orthoBasis4 lam m.val ![newCellRep hl hJ u.2, newCellRep hl hJ w.2,
          newCellRep hl hJ t.2, newCellRep hl hJ v.2] : ℂ)‖ ≤
        (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 * hsNorm s ξ := fun m => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hξm : ‖ξ m‖ ≤ hsNorm s ξ := by
        unfold hsNorm hsNormSq; refine Real.le_sqrt_of_sq_le ?_
        have hstd1 : (1 : ℝ) ≤ stdWeight s m.val := by
          unfold stdWeight
          calc (1 : ℝ) = ∏ _r : Fin 4, (1 : ℝ) := by simp
            _ ≤ ∏ r : Fin 4, ((m.val r : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => zero_le_one) fun r _ =>
                one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (m.val r)])
        calc ‖ξ m‖ ^ 2 ≤ stdWeight s m.val ^ 2 * ‖ξ m‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hstd1)
          _ ≤ ∑ k : HeadIdx4 h, stdWeight s k.val ^ 2 * ‖ξ k‖ ^ 2 :=
              Finset.single_le_sum (f := fun k : HeadIdx4 h => stdWeight s k.val ^ 2 * ‖ξ k‖ ^ 2)
                (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ m)
      have ho : |orthoBasis4 lam m.val ![newCellRep hl hJ u.2, newCellRep hl hJ w.2, newCellRep hl hJ t.2, newCellRep hl hJ v.2]| ≤
          (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 := by
        unfold orthoBasis4; rw [Finset.abs_prod]
        calc _ ≤ ∏ _r : Fin 4, (qHermiteConst lam * ((h : ℝ) + 1)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun r _ => by
                have hmem : ![newCellRep hl hJ u.2, newCellRep hl hJ w.2, newCellRep hl hJ t.2, newCellRep hl hJ v.2] r ∈
                    Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by fin_cases r <;> exact newCellRep_mem hl hJ _
                have hi : m.val r ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
                  (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
                exact (orthoQHermite_abs_le hl (m.val r) hmem).trans
                  (mul_le_mul_of_nonneg_left (by have : (m.val r : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hi; linarith) (qHermiteConst_pos hl).le)
          _ = (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 := by rw [Finset.prod_const, Finset.card_fin, mul_pow]
      exact (mul_le_mul hξm ho (abs_nonneg _) (hsNorm_nonneg s ξ)).trans_eq (by ring)
    calc ∑ m : HeadIdx4 h, ‖_‖
        ≤ ∑ _m : HeadIdx4 h, (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 * hsNorm s ξ := Finset.sum_le_sum fun m _ => hterm m
      _ ≤ ((h : ℝ) + 1) ^ 4 * ((qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 * hsNorm s ξ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (hsNorm_nonneg s ξ))
      _ = (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 8 * hsNorm s ξ := by ring
  exact (mul_le_mul hG hsum_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem wordTrace_six_conj {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D)
    (perm : Equiv.Perm (Fin D)) {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian)
    (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ)
    (u w t v t' w' : Fin J₀ × Fin J) :
    star (wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] U₀) =
      wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u, .joint w', .joint t', .joint v, .joint t, .joint w] U₀ := by
  let Y := conjugateSample hJ₀D perm U₀ Q₀
  have hY : Yᴴ = Y := (conjugateSample_isHermitian hJ₀D perm U₀ hQ₀).eq
  have hP : ∀ z : Fin J₀ × Fin J, (cellProj hJ₀ hJ perm z)ᴴ = cellProj hJ₀ hJ perm z := fun z => by
    ext i j; simp [cellProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]; split_ifs <;> simp_all
  have hwt : ∀ a b c d e f : Fin J₀ × Fin J,
      wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint a, .joint b, .joint c, .joint d, .joint e, .joint f] U₀ =
      (((D : ℝ)⁻¹ : ℂ) *
        (cellProj hJ₀ hJ perm a * Y * cellProj hJ₀ hJ perm b * Y *
         cellProj hJ₀ hJ perm c * Y * cellProj hJ₀ hJ perm d * Y *
         cellProj hJ₀ hJ perm e * Y * cellProj hJ₀ hJ perm f * Y).trace) := fun a b c d e f => by
    rw [wordTrace_eq_traceWord, traceWord, ← listWordProd_ofFn_eq_wordProd]
    simp [List.ofFn_succ, listWordProd, pushFactorMatrix, Y, Matrix.mul_assoc]
  rw [hwt u w t v t' w', hwt u w' t' v t w, star_mul', Complex.star_def,
    map_inv₀, Complex.conj_ofReal, ← Complex.star_def, ← Matrix.trace_conjTranspose]
  apply congrArg (((D : ℝ)⁻¹ : ℂ) * ·)
  simp only [Matrix.conjTranspose_mul, hY, hP, Matrix.mul_assoc]
  symm
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem cellFourCycleCoord_raw_eq_wordTrace_sum {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (hJ₀D : J₀ ∣ D) (perm : Equiv.Perm (Fin D))
    (Q₀ : CMatrix (Fin D) (Fin D)) (U₀ : Fin J₀ → Matrix.unitaryGroup (Fin (D / J₀)) ℂ) (idx : HeadIdx4 h) :
    cellFourCycleCoord hl hJ₀ hJ perm (conjugateSample hJ₀D perm U₀ Q₀) idx =
      ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
        cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
          wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u₀, .joint u₃, .joint u₂, .joint u₁] U₀ := by
  let Y := conjugateSample hJ₀D perm U₀ Q₀
  let sl := jointSlot D J₀ J hJ₀ hJ perm
  have hwt : ∀ u₀ u₁ u₂ u₃ : Fin J₀ × Fin J,
      wordTrace hJ₀ hJ hJ₀D perm Q₀ [.joint u₀, .joint u₃, .joint u₂, .joint u₁] U₀ =
        ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          (if sl a = u₀ then 1 else 0) * (if sl b = u₁ then 1 else 0) *
          (if sl c = u₂ then 1 else 0) * (if sl e = u₃ then 1 else 0) *
          (Y b a * Y c b * Y e c * Y a e) := fun u₀ u₁ u₂ u₃ => by
    rw [wordTrace_eq_traceWord, traceWord, ← listWordProd_ofFn_eq_wordProd]
    simp only [List.ofFn_succ, List.ofFn_zero, listWordProd, Matrix.mul_one, pushFactorMatrix,
      List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    apply congrArg (((D : ℝ)⁻¹ : ℂ) * ·)
    have hdiag_mul : ∀ (z : Fin J₀ × Fin J) (p q : Fin D),
        (cellProj hJ₀ hJ perm z * Y) p q = (if sl p = z then (1 : ℂ) else 0) * Y p q := fun z p q => by
      simp [cellProj, Matrix.diagonal_mul, sl]
    have htr : (cellProj hJ₀ hJ perm u₀ * Y * (cellProj hJ₀ hJ perm u₃ * Y *
          (cellProj hJ₀ hJ perm u₂ * Y * (cellProj hJ₀ hJ perm u₁ * Y)))).trace =
        ∑ a : Fin D, ∑ e : Fin D, ∑ c : Fin D, ∑ b : Fin D,
          (if sl a = u₀ then (1 : ℂ) else 0) * Y a e *
          ((if sl e = u₃ then (1 : ℂ) else 0) * Y e c) *
          ((if sl c = u₂ then (1 : ℂ) else 0) * Y c b) *
          ((if sl b = u₁ then (1 : ℂ) else 0) * Y b a) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hdiag_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.mul_sum, mul_assoc]
    dsimp only [Y] at htr
    rw [htr]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ e : Fin D, ∑ c : Fin D, ∑ b : Fin D,
          (if sl a = u₀ then (1 : ℂ) else 0) * Y a e * ((if sl e = u₃ then (1 : ℂ) else 0) * Y e c) *
            ((if sl c = u₂ then (1 : ℂ) else 0) * Y c b) * ((if sl b = u₁ then (1 : ℂ) else 0) * Y b a)
        = ∑ c : Fin D, ∑ e : Fin D, ∑ b : Fin D,
            (if sl a = u₀ then (1 : ℂ) else 0) * Y a e * ((if sl e = u₃ then (1 : ℂ) else 0) * Y e c) *
              ((if sl c = u₂ then (1 : ℂ) else 0) * Y c b) * ((if sl b = u₁ then (1 : ℂ) else 0) * Y b a) := Finset.sum_comm
      _ = ∑ c : Fin D, ∑ b : Fin D, ∑ e : Fin D,
            (if sl a = u₀ then (1 : ℂ) else 0) * Y a e * ((if sl e = u₃ then (1 : ℂ) else 0) * Y e c) *
              ((if sl c = u₂ then (1 : ℂ) else 0) * Y c b) * ((if sl b = u₁ then (1 : ℂ) else 0) * Y b a) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
            (if sl a = u₀ then (1 : ℂ) else 0) * Y a e * ((if sl e = u₃ then (1 : ℂ) else 0) * Y e c) *
              ((if sl c = u₂ then (1 : ℂ) else 0) * Y c b) * ((if sl b = u₁ then (1 : ℂ) else 0) * Y b a) := Finset.sum_comm
      _ = ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
            (if sl a = u₀ then (1 : ℂ) else 0) * (if sl b = u₁ then (1 : ℂ) else 0) *
            (if sl c = u₂ then (1 : ℂ) else 0) * (if sl e = u₃ then (1 : ℂ) else 0) *
            (Y b a * Y c b * Y e c * Y a e) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
  unfold cellFourCycleCoord
  simp_rw [hwt]
  have hpt : ∀ a b c e : Fin D,
      chartProfileTensor hl hJ₀ hJ perm (Pi.single idx (1 : ℂ)) a b c e =
        cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) (sl a) (sl b) (sl c) (sl e) :=
    chartProfileTensor_eq_cellDressed hl hJ₀ hJ perm (Pi.single idx (1 : ℂ))
  simp_rw [hpt, mul_left_comm _ ((D : ℝ)⁻¹ : ℂ), ← Finset.mul_sum]
  congr 1
  calc ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) (sl a) (sl b) (sl c) (sl e) * Y b a * Y c b * Y e c * Y a e
      = ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
            cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
            ((if sl a = u₀ then 1 else 0) * (if sl b = u₁ then 1 else 0) *
             (if sl c = u₂ then 1 else 0) * (if sl e = u₃ then 1 else 0) *
             (Y b a * Y c b * Y e c * Y a e)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_eq_single (sl a) (fun u₀ _ hu₀ => by simp [Ne.symm hu₀]) (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single (sl b) (fun u₁ _ hu₁ => by simp [Ne.symm hu₁]) (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single (sl c) (fun u₂ _ hu₂ => by simp [Ne.symm hu₂]) (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single (sl e) (fun u₃ _ hu₃ => by simp [Ne.symm hu₃]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp [mul_assoc]
    _ = ∑ u₀ : Fin J₀ × Fin J, ∑ u₁ : Fin J₀ × Fin J, ∑ u₂ : Fin J₀ × Fin J, ∑ u₃ : Fin J₀ × Fin J,
          cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃ *
          ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
            (if sl a = u₀ then 1 else 0) * (if sl b = u₁ then 1 else 0) *
            (if sl c = u₂ then 1 else 0) * (if sl e = u₃ then 1 else 0) *
            (Y b a * Y c b * Y e c * Y a e) := by
        simp_rw [Finset.mul_sum]
        -- commute the 4 `Fin D` sums past the 4 `Fin J₀ × Fin J` sums
        have hswap4 : ∀ (f : Fin D → Fin D → Fin D → Fin D → Fin J₀ × Fin J → ℂ),
            (∑ a, ∑ b, ∑ c, ∑ e, ∑ u, f a b c e u) = ∑ u, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e u := fun f => by
          trans (∑ a, ∑ b, ∑ c, ∑ u, ∑ e, f a b c e u)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
          trans (∑ a, ∑ b, ∑ u, ∑ c, ∑ e, f a b c e u)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
          trans (∑ a, ∑ u, ∑ b, ∑ c, ∑ e, f a b c e u)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          exact Finset.sum_comm
        rw [hswap4]; refine Finset.sum_congr rfl fun u₀ _ => ?_
        rw [hswap4]; refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [hswap4]; refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [hswap4]

/-- **Zero-Order Cell-Map Convergence (`F_D^cell(0) → 0` in `HsHead s (hSeq i)`):**
combines the calibrated-to-raw, raw-to-geodesic, occupancy-stability, and model-to-native transfers. -/
theorem cellMeanMap_zero_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (published : MeckesMeckesCor17) (L : ComplexLaboratory lam)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun i => ‖physMeanMap (c := c) hl L s hSeq (effAStar hl hs) (effGStar hl hs) i 0‖) atTop (𝓝 0) := by
  let A_star := effAStar hl hs
  let G_star := effGStar hl hs
  have hA : 0 < A_star := effAStar_pos hl hs
  have hG : 0 < G_star := effGStar_pos hl hs
  have hsup := fun r => eff_good_chart_conc_compl_superpoly hl hs published hc L hSeq r
  let Mbar : ℝ := selectedMbar lam
  have hMbar_ge1 : 1 ≤ Mbar := selectedMbar_ge_one lam
  have hMbar_pos : 0 < Mbar := lt_of_lt_of_le zero_lt_one hMbar_ge1
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  obtain ⟨C_B, hCB_pos, hB_bd⟩ := sampleFourCycle_uniform_bounds hl hs hMbar_pos.le hA.le hG.le
  obtain ⟨Cw4, Pw4, hCw4_nn, hCw4⟩ := wordErrBound_le_poly Mbar hMbar_ge1 4
  let M_cum : ℝ := 1 + ∑ r : Fin 5, ((nativeQCumulant_chebRep hl r.val).norm + 1)
  have hMcum1 : 1 ≤ M_cum := by
    dsimp only [M_cum]
    have : 0 ≤ ∑ r : Fin 5, ((nativeQCumulant_chebRep hl r.val).norm + 1) :=
      Finset.sum_nonneg fun r _ => by linarith [(nativeQCumulant_chebRep hl r.val).norm_nonneg (chebR_pos hl).le]
    linarith
  let C_G : ℝ := (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4
  let C_dress : ℝ := (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4
  let C_good : ℝ := 4 * C_G * (Mbar + 1) ^ 3 * (2 * Mbar + 3) +
    C_dress * (1 + Cw4 + (Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4)
  let P_h : ℕ := 4 * s + 16
  let P_K : ℕ := max 5 (4 + Pw4 + 2)
  have hlim_mod := modelFourCycleObs_eff_tendsto_zero hl hc L s hSeq hsub
  have hlim_good := (sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub P_h P_K 0
    (show (0 : ℝ) < 1 / 8 by norm_num)).const_mul C_good
  rw [mul_zero] at hlim_good
  have hlim_bad : Tendsto (fun i =>
      (C_B + C_dress * M_cum ^ 4 * (Fintype.card (RootedCactus 4) : ℝ)) *
      (((hSeq i : ℝ) + 1) ^ P_h * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 4) *
      (effFactoryMeasure hl c L i
        {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
          chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1 ∧
          pureCellConcEvent (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i)
            w.2.2 (effQ0 hl c L i) ((D i : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1)}).toReal) atTop (𝓝 0) := by
    have h1 := (hsup 1).const_mul (C_B + C_dress * M_cum ^ 4 * (Fintype.card (RootedCactus 4) : ℝ))
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h1
    filter_upwards [eff_K_le_rpow_eventually hl hc L (show (0 : ℝ) < 1 / 8 by norm_num),
      eff_sublog_h_pow_le_rpow_eventually L hSeq hsub P_h (show (0 : ℝ) < 1 / 2 by norm_num),
      hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hKi hhi hD1
    have hD0 : 0 < (D i : ℝ) := by linarith
    have hK4 : ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 4 ≤ (D i : ℝ) ^ (1 / 2 : ℝ) := by
      calc _ ≤ ((D i : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hKi 4
        _ = (D i : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul_natCast hD0.le]; norm_num
    have hprod : ((hSeq i : ℝ) + 1) ^ P_h * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 4 ≤ (D i : ℝ) ^ 1 := by
      calc _ ≤ (D i : ℝ) ^ (1 / 2 : ℝ) * (D i : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul hhi hK4 (by positivity) (by positivity)
        _ = (D i : ℝ) ^ 1 := by rw [← Real.rpow_add hD0]; norm_num
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod ENNReal.toReal_nonneg) (by positivity)
  have hlim_tot := (hlim_good.add hlim_bad).add hlim_mod
  simp only [add_zero] at hlim_tot
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_tot
  filter_upwards [eff_eq_selected_eventually hl hc L, selectedQ0_refAdmitted_eventually hl hc L,
    eff_cumulant_disc_le_selectedEpsilonTotal hl hc L,
    (selectedEpsilonTotal_tendsto_zero hl L).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (16 : ℝ))] with i heff hsel hdisc hε1 hD16
  have hDpos : 0 < (D i : ℝ) := by linarith
  have hDnat : 0 < 2 ^ L.N i := Nat.two_pow_pos (L.N i)
  have hN1 : 1 ≤ L.N i := by
    by_contra hlt; push_neg at hlt
    have h0 : L.N i = 0 := Nat.lt_one_iff.mp hlt
    have : (D i : ℝ) = 1 := by simp [D, h0]
    linarith
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
  let μ := effFactoryMeasure hl c L i
  let h := hSeq i
  let J₀ := effJ0 hl c L i
  let J := effJ hl c L i
  let hJ₀ := effJ0_pos hl c L i
  let hJ := effJ_pos hl c L i
  let hJ₀D := effJ0_dvd hl c L i
  let hJD := effJ_dvd hl c L i
  let nBar := effMeanCount hl c L i
  let Q₀ := effQ0 hl c L i
  let m := coarseMoment hJ₀D Q₀
  let modVec : HsHead s h := (HsHead.toSubEquiv s h).symm (modelFourCycleObs hl (D := 2 ^ L.N i) hJ nBar m h)
  let natVec : HsHead s h := (HsHead.toSubEquiv s h).symm (nativeFourCycleTarget hl h 0)
  have htri : ‖physMeanMap (c := c) hl L s hSeq A_star G_star i 0‖ ≤
      ‖(∫ w, sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 ∂μ) -
        modVec‖ + hsNorm s (modelFourCycleObs hl (D := 2 ^ L.N i) hJ nBar m h - nativeFourCycleTarget hl h 0).val := by
    have hrew : physMeanMap (c := c) hl L s hSeq A_star G_star i 0 =
        ((∫ w, sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 ∂μ) -
          modVec) + (modVec - natVec) := by unfold physMeanMap; abel
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
    dsimp only [modVec, natVec]; rw [← map_sub, HsHead.norm_def]; rfl
  refine htri.trans (add_le_add ?_ le_rfl)
  have hint_s : Integrable (fun w => sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ s h A_star G_star w 0) μ :=
    Integrable.of_bound (sampleFourCycle_measurable hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ s h A_star G_star 0).aestronglyMeasurable
      (C_B * ((h : ℝ) + 1) ^ (4 * s + 8))
      (Eventually.of_forall fun w => (hB_bd hN1 hJ₀ hJ (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ h w (ξ := 0) (by simp [(chartFixedRadius_pos A_star G_star).le])).1)
  have hint : Integrable (fun w => sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ s h A_star G_star w 0 - modVec) μ :=
    hint_s.sub (integrable_const modVec)
  have hsub_int : (∫ w, sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ s h A_star G_star w 0 ∂μ) - modVec =
      ∫ w, (sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ s h A_star G_star w 0 - modVec) ∂μ := by
    rw [integral_sub hint_s (integrable_const modVec), integral_const, probReal_univ, one_smul]
  rw [hsub_int]
  have hm_bd : ∀ r : ℕ, r ≤ 4 → ∀ α : Fin r → Fin J₀, ‖normCumulantArray J₀ m r α‖ ≤ M_cum := fun r hr α => by
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
    · unfold normCumulantArray; rw [coarseCumulant]; simp; linarith
    · have h1 := hdisc r (Finset.mem_Icc.mpr ⟨hr0, by omega⟩)
      have hpt_d : ‖normCumulantArray J₀ m r α - nativeCumulantCellAvg hl hJ₀ r α‖ ≤ 1 :=
        (Finset.single_le_sum (f := fun βs => ‖normCumulantArray J₀ m r βs - nativeCumulantCellAvg hl hJ₀ r βs‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ α)).trans (h1.trans hε1)
      have hnat_bd : ‖nativeCumulantCellAvg hl hJ₀ r α‖ ≤ (nativeQCumulant_chebRep hl r).norm := by
        rw [nativeCumulantCellAvg_eq_tsum_cheb hl hJ₀ hr0 α, Complex.norm_real, Real.norm_eq_abs]
        have hsum_abs : Summable (fun ns : Fin r → ℕ => |(nativeQCumulant_chebRep hl r).coeff ns|) :=
          (nativeQCumulant_chebRep hl r).summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun ns =>
            le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (chebR_gt_one hl).le)
        have hle : ∀ ns : Fin r → ℕ, |(nativeQCumulant_chebRep hl r).coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (α j)| ≤
            |(nativeQCumulant_chebRep hl r).coeff ns| := fun ns => by
          rw [abs_mul, Finset.abs_prod]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => cellCheb_abs_le_one hl hJ₀ (ns j) (α j))
        calc |∑' ns, _| ≤ ∑' ns, |(nativeQCumulant_chebRep hl r).coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (α j)| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (Summable.of_abs (hsum_abs.of_nonneg_of_le (fun _ => abs_nonneg _) hle)).norm
          _ ≤ ∑' ns, |(nativeQCumulant_chebRep hl r).coeff ns| := (hsum_abs.of_nonneg_of_le (fun _ => abs_nonneg _) hle).tsum_le_tsum hle hsum_abs
          _ ≤ (nativeQCumulant_chebRep hl r).norm := nativeQCumulant_chebRep_tsum_abs_le_norm hl r
      have htri_c := norm_le_insert' (normCumulantArray J₀ m r α) (nativeCumulantCellAvg hl hJ₀ r α)
      have hsum_ge : (nativeQCumulant_chebRep hl r).norm + 1 ≤ M_cum := by
        dsimp only [M_cum]
        have hsingle := Finset.single_le_sum (f := fun j : Fin 5 => (nativeQCumulant_chebRep hl j.val).norm + 1)
          (fun j _ => by linarith [(nativeQCumulant_chebRep hl j.val).norm_nonneg (chebR_pos hl).le])
          (Finset.mem_univ (⟨r, by omega⟩ : Fin 5))
        linarith
      linarith
  -- Uniform norm bound on `modVec` (for the bad branch)
  have hK_eq : (Fintype.card (Fin J₀ × Fin J) : ℝ) = (J₀ : ℝ) * (J : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hK_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) := by
    have : 1 ≤ J₀ * J := Nat.mul_pos hJ₀ hJ; exact_mod_cast this
  have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hcard_idx : ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
    have hc : (Finset.univ : Finset (HeadIdx4 h)).card ≤ (h + 1) ^ 4 := by
      let f : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun idx r =>
        ⟨idx.val r, Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (f := fun j => idx.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property))⟩
      exact (Fintype.card_le_of_injective f fun a b hab => by ext r; exact congrArg Fin.val (congrFun hab r)).trans_eq (by simp)
    exact_mod_cast hc
  have hhs_of_pt : ∀ (v : HeadIdx4 h → ℂ) {B : ℝ}, 0 ≤ B → (∀ idx, ‖v idx‖ ≤ B) →
      hsNorm s v ≤ ((h : ℝ) + 1) ^ (4 * s + 4) * B := fun v B hB hv => by
    unfold hsNorm hsNormSq; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hstd : ∀ idx : HeadIdx4 h, stdWeight s idx.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun idx => by
      unfold stdWeight
      calc ∏ r : Fin 4, ((idx.val r : ℝ) + 1) ^ s
          ≤ ∏ _r : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity) fun r _ => by
            have hi : idx.val r ≤ h := le_trans (Finset.single_le_sum (f := fun j => idx.val j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
              (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp idx.property)
            exact pow_le_pow_left₀ (by positivity) (by have : (idx.val r : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hi; linarith) s
        _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    calc ∑ idx : HeadIdx4 h, stdWeight s idx.val ^ 2 * ‖v idx‖ ^ 2
        ≤ ∑ _idx : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s)) ^ 2 * B ^ 2 :=
          Finset.sum_le_sum fun idx _ => mul_le_mul (pow_le_pow_left₀ (stdWeight_pos s _).le (hstd idx) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (hv idx) 2) (sq_nonneg _) (by positivity)
      _ ≤ ((h : ℝ) + 1) ^ 4 * ((((h : ℝ) + 1) ^ (4 * s)) ^ 2 * B ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_idx (by positivity)
      _ ≤ (((h : ℝ) + 1) ^ (4 * s + 4) * B) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1h (by omega)) (sq_nonneg _)
  have hsingle_dress : ∀ (idx : HeadIdx4 h) (u₀ u₁ u₂ u₃ : Fin J₀ × Fin J),
      ‖cellDressedTensor hl hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃‖ ≤ C_dress * ((h : ℝ) + 1) ^ 8 := fun idx u₀ u₁ u₂ u₃ => by
    have h1 := norm_cellDressedTensor_le hl (s := 0) hJ (Pi.single idx (1 : ℂ)) u₀ u₁ u₂ u₃
    have hhs0 : hsNorm 0 (Pi.single idx (1 : ℂ)) = 1 := by
      unfold hsNorm hsNormSq stdWeight
      have hsum : (∑ k : HeadIdx4 h, (∏ _r : Fin 4, ((k.val _r : ℝ) + 1) ^ 0) ^ 2 * ‖(Pi.single idx (1 : ℂ) : HeadIdx4 h → ℂ) k‖ ^ 2) = 1 := by
        rw [Finset.sum_eq_single idx]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rw [hsum, Real.sqrt_one]
    simpa [C_dress, hhs0, mul_one] using h1
  have hD_eq : 2 ^ L.N i = J₀ * (2 ^ L.N i / J₀) := (Nat.mul_div_cancel' hJ₀D).symm
  have hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]) :=
    coarseMoment_cyclic hJ₀D Q₀
  have hnBar_nn : ∀ u, 0 ≤ nBar u / (D i : ℝ) := fun u => div_nonneg (interchangeMeanCount_nonneg _ _ _ u) hDpos.le
  have hnBar_le1 : ∀ u, nBar u / (D i : ℝ) ≤ 1 := fun u => by
    have hsum := interchangeMeanCount_sum hJ₀ hJ (physicalInterchangeMeasure lam (effB hl c L i) (effTau hl c L i) (2 ^ L.N i))
    have hle : nBar u ≤ (D i : ℝ) :=
      (Finset.single_le_sum (fun v _ => interchangeMeanCount_nonneg hJ₀ hJ _ v) (Finset.mem_univ u)).trans_eq hsum
    exact (div_le_one hDpos).mpr hle
  -- Bound `‖modVec‖` via `geodesicWordMean_eq_cactus_sum`
  have hmod_norm : ‖modVec‖ ≤ C_dress * M_cum ^ 4 * (Fintype.card (RootedCactus 4) : ℝ) *
      ((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ 4 := by
    have hpt : ∀ idx : HeadIdx4 h, ‖modelFourCycleCoord hl (D := 2 ^ L.N i) hJ nBar m h idx‖ ≤
        C_dress * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 *
          ((Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4) := fun idx => by
      unfold modelFourCycleCoord
      have hg_bd : ∀ xs : Fin 4 → Fin J₀ × Fin J,
          ‖geodesicWordMean (2 ^ L.N i / J₀) nBar m (List.ofFn fun r => WordFactor.joint (xs r))‖ ≤
            (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 := fun xs => by
        rw [geodesicWordMean_eq_cactus_sum hJ₀ hD_eq nBar m hm_cyc xs]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun T _ => ?_).trans (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        rw [norm_mul]
        have hcp : ‖cumulantProd J₀ m T (fun r => (xs r).1)‖ ≤ M_cum ^ 4 := by
          rw [cumulantProd_eq_listProd]; unfold cumulantListProd
          have hL : ∀ L : List (List (Fin 4)), (∀ B ∈ L, B.length ≤ 4) →
              ‖(L.map fun B => normCumulantArray J₀ m B.length (fun r => (xs (B.get r)).1)).prod‖ ≤ M_cum ^ L.length := by
            intro L; induction L with
            | nil => intro _; simp
            | cons B tl ih =>
              intro hlen; simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
              rw [norm_mul, mul_comm (M_cum ^ tl.length)]
              exact mul_le_mul (hm_bd B.length (hlen B List.mem_cons_self) _)
                (ih fun B' hB' => hlen B' (List.mem_cons_of_mem _ hB')) (norm_nonneg _) (by linarith)
          exact (hL (cactusBlocks T) (cactusBlocks_length_le T)).trans (pow_le_pow_right₀ hMcum1 (cactusBlocks_length_le_n T))
        have hkw : ‖((krewerasBlocks T).map fun B => krewerasBlockWeight (fun u => nBar u / (D i : ℝ)) xs B).prod‖ ≤ 1 := by
          have hL : ∀ L : List (Finset (Fin 4)),
              ‖(L.map fun B => krewerasBlockWeight (fun u => nBar u / (D i : ℝ)) xs B).prod‖ ≤ 1 := by
            intro L; induction L with
            | nil => simp
            | cons B tl ih =>
              simp only [List.map_cons, List.prod_cons, norm_mul]
              have hB1 : ‖krewerasBlockWeight (fun u => nBar u / (D i : ℝ)) xs B‖ ≤ 1 := by
                by_cases hne : B.Nonempty
                · obtain ⟨i₀, hi₀⟩ := hne; rw [krewerasBlockWeight_const_eq _ xs i₀ hi₀]
                  split_ifs
                  · rw [Complex.norm_real, Real.norm_of_nonneg (hnBar_nn _)]; exact hnBar_le1 _
                  · simp
                · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold krewerasBlockWeight; simp
              exact (mul_le_mul hB1 ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          exact hL _
        exact (mul_le_mul hcp hkw (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      refine (norm_sum_le _ _).trans ?_
      calc ∑ u₀ : Fin J₀ × Fin J, ‖_‖
          ≤ ∑ _u₀ : Fin J₀ × Fin J, ∑ _u₁ : Fin J₀ × Fin J, ∑ _u₂ : Fin J₀ × Fin J, ∑ _u₃ : Fin J₀ × Fin J,
              (C_dress * ((h : ℝ) + 1) ^ 8 * ((Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4)) := by
            refine Finset.sum_le_sum fun u₀ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₁ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₂ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₃ _ => ?_)))
            rw [norm_mul]
            have hwl : [.joint u₀, .joint u₃, .joint u₂, .joint u₁] =
                List.ofFn (fun r : Fin 4 => WordFactor.joint (![u₀, u₃, u₂, u₁] r)) := by simp [List.ofFn_succ]
            rw [hwl]
            exact mul_le_mul (hsingle_dress idx u₀ u₁ u₂ u₃) (hg_bd ![u₀, u₃, u₂, u₁]) (norm_nonneg _) (by positivity)
        _ = _ := by simp; ring
    have h1 : ‖modVec‖ ≤ hsNorm s (modelFourCycleCoord hl (D := 2 ^ L.N i) hJ nBar m h) := by
      rw [HsHead.norm_def]; exact hsNorm_hermCyclicProj_le s h _
    refine h1.trans ((hhs_of_pt _ (by positivity) hpt).trans ?_)
    have hpow_h : ((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 8 ≤ ((h : ℝ) + 1) ^ P_h := by
      rw [← pow_add]; exact pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
    have hrew : ((h : ℝ) + 1) ^ (4 * s + 4) *
        (C_dress * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4)) =
        C_dress * M_cum ^ 4 * (Fintype.card (RootedCactus 4) : ℝ) *
          (((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 4 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_h (by positivity)) (by positivity)
  -- Split integral into good event `G` and complement `Gᶜ`
  let G : Set (FactorySpace (2 ^ L.N i) J₀) :=
    {w | goodAdmitted hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w.2.2 w.2.1 ∧
      pureCellConcEvent hJ₀ hJ hJ₀D w.2.2 Q₀ ((D i : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1}
  let f : FactorySpace (2 ^ L.N i) J₀ → HsHead s h := fun w =>
    sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 - modVec
  let B_good : ℝ := C_good * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (effTheta hl c L i)⁻¹ ^ 0 * (D i : ℝ) ^ (-(1 / 8 : ℝ)))
  let B_bad : ℝ := (C_B + C_dress * M_cum ^ 4 * (Fintype.card (RootedCactus 4) : ℝ)) *
      (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ 4)
  have hgood_pt : ∀ w ∈ G, ‖f w‖ ≤ B_good := fun w hw => by
    rcases hw with ⟨hgood, hch, hpure⟩
    rcases hgood with ⟨href, hocc, hhaar⟩
    let sl := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Y_mat := conjugateSample hJ₀D w.2.2 w.2.1 Q₀
    let Y_blk := asBlocks sl Y_mat
    let nCell : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u)
    have hQ0_herm : Q₀.IsHermitian := href.2.2.2.2.2.2.2.2.1
    have hQ0_norm : ‖Q₀‖ ≤ Mbar := href.2.2.2.2.2.2.2.2.2
    have hY_norm : ‖Y_mat‖ ≤ Mbar := (conjugateSample_opNorm_le hJ₀D w.2.2 w.2.1 Q₀).trans hQ0_norm
    have hdim : ∑ u : Fin J₀ × Fin J, Joint.size (FibreOf sl u) = (D i : ℝ) := by
      dsimp only [D, Joint.size]
      have hcard : ∑ u : Fin J₀ × Fin J, Fintype.card (FibreOf sl u) = 2 ^ L.N i := by
        simpa using (Fintype.card_sigma (α := FibreOf sl)).symm.trans (Fintype.card_congr (rankEquiv sl))
      exact_mod_cast hcard
    have hgb := goodBranch_core hDpos hdim (isHermitian_asBlocks sl (conjugateSample_isHermitian hJ₀D w.2.2 w.2.1 hQ0_herm))
      (by rw [l2_opNorm_asBlocks]; exact hY_norm) hMbar_pos.le
      href.2.2.2.2.1 href.2.2.2.2.2.1 hhaar.1 hhaar.2 href.2.2.2.2.2.2.2.1
    have hQ_eq : Q_base = calibrateBlocks (FibreOf sl) (D i : ℝ) (centerBlocks Y_blk) := by
      dsimp only [Q_base]; unfold factoryBaseBlocks; rw [dif_pos ⟨href, hocc, hhaar⟩]
    have hQ_norm : ‖Q_mat‖ ≤ Mbar + 1 := by
      rw [l2_opNorm_unblocks, hQ_eq]
      exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hgb.1.norm
    have hQ_diff : ‖Q_mat - Y_mat‖ ≤ (2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i := by
      have hsub : Q_mat - Y_mat = unblocks sl (Q_base - Y_blk) := by ext p q; simp [Q_mat, Y_blk, unblocks, asBlocks]
      rw [hsub, l2_opNorm_unblocks, hQ_eq, ← hK_eq]; exact hgb.2
    -- Value of `sampleFourCycle ... w 0` equals `cellFourCycleObs ... Q_mat`
    have hval : sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 =
        cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Q_mat Q_mat Q_mat Q_mat := by
      have hcm : permChartMatrix hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star
          (fun _ => (0 : HsHead s h).toSub.val) w = Q_mat :=
        permChartMatrix_zero hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w
      unfold sampleFourCycle
      rw [hcm, ← cellFourCycleObs4_diag]
    -- Split `f w = (cellFourCycleObs4 Q_mat - cellFourCycleObs4 Y_mat) + (cellFourCycleObs Y_mat - modVec)`
    let rawVec : HsHead s h := cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat Y_mat Y_mat Y_mat
    have htri_w : ‖f w‖ ≤ ‖sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 - rawVec‖ +
        ‖rawVec - modVec‖ := by
      have : f w = (sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 - rawVec) +
          (rawVec - modVec) := by dsimp only [f]; abel
      rw [this]; exact norm_add_le _ _
    -- Piece A: `‖cellFourCycleObs4 Q_mat - cellFourCycleObs4 Y_mat‖` by 4-term telescoping + `norm_cellFourCycleObs4_le`
    have hpieceA : ‖sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 - rawVec‖ ≤
        4 * C_G * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by
      rw [hval]
      have htel : cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Q_mat Q_mat Q_mat Q_mat -
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat Y_mat Y_mat Y_mat =
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h (Q_mat - Y_mat) Q_mat Q_mat Q_mat +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat (Q_mat - Y_mat) Q_mat Q_mat +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat Y_mat (Q_mat - Y_mat) Q_mat +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat Y_mat Y_mat (Q_mat - Y_mat) := by
        apply (HsHead.toSubEquiv s h).injective
        ext idx
        simp only [map_sub, map_add, cellFourCycleObs4, LinearEquiv.apply_symm_apply,
          Submodule.coe_sub, Submodule.coe_add, Pi.sub_apply, Pi.add_apply]
        have hproj : hermCyclicProj h (cellFourCycleCoord4 hl hJ₀ hJ w.2.2 Q_mat Q_mat Q_mat Q_mat) -
              hermCyclicProj h (cellFourCycleCoord4 hl hJ₀ hJ w.2.2 Y_mat Y_mat Y_mat Y_mat) =
            hermCyclicProj h (cellFourCycleCoord4 hl hJ₀ hJ w.2.2 (Q_mat - Y_mat) Q_mat Q_mat Q_mat) +
            hermCyclicProj h (cellFourCycleCoord4 hl hJ₀ hJ w.2.2 Y_mat (Q_mat - Y_mat) Q_mat Q_mat) +
            hermCyclicProj h (cellFourCycleCoord4 hl hJ₀ hJ w.2.2 Y_mat Y_mat (Q_mat - Y_mat) Q_mat) +
            hermCyclicProj h (cellFourCycleCoord4 hl hJ₀ hJ w.2.2 Y_mat Y_mat Y_mat (Q_mat - Y_mat)) := by
          simp only [← map_add, ← map_sub]
          congr 1; funext k; unfold cellFourCycleCoord4
          simp only [Pi.sub_apply, Pi.add_apply, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Matrix.sub_apply]
          congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
        exact congr_fun hproj idx
      rw [htel]
      have hb1 := norm_cellFourCycleObs4_le hl hDnat hJ₀ hJ w.2.2 s h (Q_mat - Y_mat) Q_mat Q_mat Q_mat
      have hb2 := norm_cellFourCycleObs4_le hl hDnat hJ₀ hJ w.2.2 s h Y_mat (Q_mat - Y_mat) Q_mat Q_mat
      have hb3 := norm_cellFourCycleObs4_le hl hDnat hJ₀ hJ w.2.2 s h Y_mat Y_mat (Q_mat - Y_mat) Q_mat
      have hb4 := norm_cellFourCycleObs4_le hl hDnat hJ₀ hJ w.2.2 s h Y_mat Y_mat Y_mat (Q_mat - Y_mat)
      have hY1 : ‖Y_mat‖ ≤ Mbar + 1 := by linarith
      have hC_nn : 0 ≤ C_G := mul_nonneg ((nativeG4_chebRep hl).norm_nonneg (chebR_pos hl).le) (by positivity)
      have hterm_le : ∀ {A₁ A₂ A₃ A₄ : Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ},
          ‖A₁‖ * ‖A₂‖ * ‖A₃‖ * ‖A₄‖ ≤ (Mbar + 1) ^ 3 * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i) →
          C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖A₁‖ * ‖A₂‖ * ‖A₃‖ * ‖A₄‖ ≤
            C_G * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by
        intro A₁ A₂ A₃ A₄ h4
        have hht : factoryHaarTol L.N i ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          unfold factoryHaarTol; exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (D i : ℝ)) (by norm_num)
        have hhh : ((h : ℝ) + 1) ^ (4 * s + 8) ≤ ((h : ℝ) + 1) ^ P_h := pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
        have hKK : ((J₀ : ℝ) * (J : ℝ)) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
          calc _ = ((J₀ : ℝ) * (J : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
        calc C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖A₁‖ * ‖A₂‖ * ‖A₃‖ * ‖A₄‖
            = C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (‖A₁‖ * ‖A₂‖ * ‖A₃‖ * ‖A₄‖) := by ring
          _ ≤ C_G * ((h : ℝ) + 1) ^ P_h * ((Mbar + 1) ^ 3 * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ)))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hhh hC_nn) ?_ (by positivity) (by positivity)
              refine h4.trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hKK (by positivity)) hht
                (by unfold factoryHaarTol; positivity) (by positivity)) (by positivity))
          _ = _ := by ring
      have hp1 : ‖Q_mat - Y_mat‖ * ‖Q_mat‖ * ‖Q_mat‖ * ‖Q_mat‖ ≤ (Mbar + 1) ^ 3 * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i) := by
        have := mul_le_mul (mul_le_mul (mul_le_mul hQ_diff hQ_norm (norm_nonneg _) (by unfold factoryHaarTol; positivity))
          hQ_norm (norm_nonneg _) (by unfold factoryHaarTol; positivity)) hQ_norm (norm_nonneg _) (by unfold factoryHaarTol; positivity)
        linarith
      have hp2 : ‖Y_mat‖ * ‖Q_mat - Y_mat‖ * ‖Q_mat‖ * ‖Q_mat‖ ≤ (Mbar + 1) ^ 3 * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i) := by
        have := mul_le_mul (mul_le_mul (mul_le_mul hY1 hQ_diff (norm_nonneg _) (by positivity))
          hQ_norm (norm_nonneg _) (by unfold factoryHaarTol; positivity)) hQ_norm (norm_nonneg _) (by unfold factoryHaarTol; positivity)
        linarith
      have hp3 : ‖Y_mat‖ * ‖Y_mat‖ * ‖Q_mat - Y_mat‖ * ‖Q_mat‖ ≤ (Mbar + 1) ^ 3 * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i) := by
        have := mul_le_mul (mul_le_mul (mul_le_mul hY1 hY1 (norm_nonneg _) (by positivity))
          hQ_diff (norm_nonneg _) (by positivity)) hQ_norm (norm_nonneg _) (by unfold factoryHaarTol; positivity)
        linarith
      have hp4 : ‖Y_mat‖ * ‖Y_mat‖ * ‖Y_mat‖ * ‖Q_mat - Y_mat‖ ≤ (Mbar + 1) ^ 3 * ((2 * Mbar + 3) * ((J₀ : ℝ) * (J : ℝ)) * factoryHaarTol L.N i) := by
        have := mul_le_mul (mul_le_mul (mul_le_mul hY1 hY1 (norm_nonneg _) (by positivity))
          hY1 (norm_nonneg _) (by positivity)) hQ_diff (norm_nonneg _) (by positivity)
        linarith
      have hnt : ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h (Q_mat - Y_mat) Q_mat Q_mat Q_mat +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat (Q_mat - Y_mat) Q_mat Q_mat +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat Y_mat (Q_mat - Y_mat) Q_mat +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat Y_mat Y_mat (Q_mat - Y_mat)‖ ≤
          ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h (Q_mat - Y_mat) Q_mat Q_mat Q_mat‖ +
          ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat (Q_mat - Y_mat) Q_mat Q_mat‖ +
          ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat Y_mat (Q_mat - Y_mat) Q_mat‖ +
          ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Y_mat Y_mat Y_mat (Q_mat - Y_mat)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      linarith [hb1.trans (hterm_le hp1), hb2.trans (hterm_le hp2), hb3.trans (hterm_le hp3), hb4.trans (hterm_le hp4)]
    -- Piece B: `‖rawVec - modVec‖` via `cellFourCycleCoord_raw_eq_wordTrace_sum`, `pureCellConcEvent`, `wordTrace_mean_sub_geodesic_le`, `geodesicWordMean_sub_nBar_le`
    have hpieceB : ‖rawVec - modVec‖ ≤
        C_dress * (1 + Cw4 + (Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) *
          (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by
      have hraw_eq : rawVec = (HsHead.toSubEquiv s h).symm (cellFourCycleObs hl hJ₀ hJ w.2.2 h Y_mat) := by
        dsimp only [rawVec]; exact cellFourCycleObs4_diag hl hJ₀ hJ w.2.2 s h Y_mat
      have h1 : ‖rawVec - modVec‖ ≤ hsNorm s (fun idx => cellFourCycleCoord hl hJ₀ hJ w.2.2 Y_mat idx -
          modelFourCycleCoord hl (D := 2 ^ L.N i) hJ nBar m h idx) := by
        rw [hraw_eq, HsHead.norm_def]
        change hsNorm s (hermCyclicProj h (cellFourCycleCoord hl hJ₀ hJ w.2.2 Y_mat) -
          hermCyclicProj h (modelFourCycleCoord hl (D := 2 ^ L.N i) hJ nBar m h)) ≤ _
        rw [← map_sub]; exact hsNorm_hermCyclicProj_le s h _
      have hn0_pos : 0 < 2 ^ L.N i / J₀ := Nat.div_pos (Nat.le_of_dvd hDnat hJ₀D) hJ₀
      have hn0_eq : ((2 ^ L.N i / J₀ : ℕ) : ℝ) = (D i : ℝ) / (J₀ : ℝ) := by
        have hJ0p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
        have hmul : (J₀ : ℝ) * ((2 ^ L.N i / J₀ : ℕ) : ℝ) = (D i : ℝ) := by exact_mod_cast hD_eq.symm
        field_simp [hJ0p.ne']; linarith
      have hnCell_nn : ∀ u, 0 ≤ nCell u / (D i : ℝ) := fun u => div_nonneg (Nat.cast_nonneg _) hDpos.le
      have hnCell_le1 : ∀ u, nCell u / (D i : ℝ) ≤ 1 := fun u => by
        have hle : nCell u ≤ (D i : ℝ) :=
          (Finset.single_le_sum (f := fun v => Joint.size (FibreOf sl v))
            (fun v _ => Nat.cast_nonneg _) (Finset.mem_univ u)).trans_eq hdim
        exact (div_le_one hDpos).mpr hle
      have hp_diff : ∀ u, |nCell u / (D i : ℝ) - nBar u / (D i : ℝ)| ≤ factoryOccTol L.N i := fun u => by
        rw [← sub_div, abs_div, abs_of_pos hDpos]
        have hu := hocc.2 u
        have hle1 : nBar u ≤ (D i : ℝ) := by have := hnBar_le1 u; exact (div_le_one hDpos).mp this
        calc |nCell u - nBar u| / (D i : ℝ)
            ≤ (factoryOccTol L.N i * nBar u) / (D i : ℝ) := div_le_div_of_nonneg_right hu hDpos.le
          _ = factoryOccTol L.N i * (nBar u / (D i : ℝ)) := by ring
          _ ≤ factoryOccTol L.N i * 1 := mul_le_mul_of_nonneg_left (hnBar_le1 u) (by unfold factoryOccTol; positivity)
          _ = factoryOccTol L.N i := mul_one _
      have hword_tot : ∀ u₀ u₁ u₂ u₃ : Fin J₀ × Fin J,
          ‖wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ [.joint u₀, .joint u₃, .joint u₂, .joint u₁] w.2.1 -
            geodesicWordMean (2 ^ L.N i / J₀) nBar m [.joint u₀, .joint u₃, .joint u₂, .joint u₁]‖ ≤
          (1 + Cw4 + (Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) *
            ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := fun u₀ u₁ u₂ u₃ => by
        let xs : Fin 4 → Fin J₀ × Fin J := ![u₀, u₃, u₂, u₁]
        have hwl : [.joint u₀, .joint u₃, .joint u₂, .joint u₁] = List.ofFn fun r => WordFactor.joint (xs r) := by
          simp [List.ofFn_succ, xs]
        let wl := List.ofFn fun r => WordFactor.joint (xs r)
        have h1c : ‖wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ wl w.2.1 -
              ∫ x, wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ wl x ∂coarseHaarMeasure (2 ^ L.N i) J₀‖ ≤ (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
          (hpure.1 xs).le
        have h2c := wordTrace_mean_sub_geodesic_le published hDnat hJ₀ hJ hn0_pos hJ₀D hJD w.2.2 hMbar_pos hQ0_norm wl
        rw [show wl.length = 4 by simp [wl]] at h2c
        have h3c := geodesicWordMean_sub_nBar_le hJ₀ hD_eq hMcum1 (by unfold factoryOccTol; positivity)
          hnCell_nn hnCell_le1 hnBar_nn hnBar_le1 hp_diff hm_cyc hm_bd xs
        have htri3 : ‖wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ wl w.2.1 - geodesicWordMean (2 ^ L.N i / J₀) nBar m wl‖ ≤
            (D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 +
              (Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * factoryOccTol L.N i) := by
          have hsp : wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ wl w.2.1 - geodesicWordMean (2 ^ L.N i / J₀) nBar m wl =
              (wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ wl w.2.1 - ∫ x, wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ wl x ∂coarseHaarMeasure (2 ^ L.N i) J₀) +
              ((∫ x, wordTrace hJ₀ hJ hJ₀D w.2.2 Q₀ wl x ∂coarseHaarMeasure (2 ^ L.N i) J₀ - geodesicWordMean (2 ^ L.N i / J₀) nCell m wl) +
              (geodesicWordMean (2 ^ L.N i / J₀) nCell m wl - geodesicWordMean (2 ^ L.N i / J₀) nBar m wl)) := by ring
          rw [hsp]
          have h3c' : ‖geodesicWordMean (2 ^ L.N i / J₀) nCell m wl - geodesicWordMean (2 ^ L.N i / J₀) nBar m wl‖ ≤
              (Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * factoryOccTol L.N i) := by
            refine h3c.trans_eq ?_; norm_num
          linarith [(norm_add_le _ _).trans (add_le_add h1c ((norm_add_le _ _).trans (add_le_add h2c h3c')))]
        rw [hwl]; refine htri3.trans ?_
        have hJ0_leK : (J₀ : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt hJ)
        have hterm1 : (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 * ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [one_mul]
          have h1 : (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          exact h1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK_ge1))
        have hterm2 : wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
            Cw4 * ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          have hw := hCw4 J₀ (Nat.succ_le_of_lt hJ₀)
          rw [hn0_eq, div_pow, div_div_eq_mul_div, mul_comm _ ((J₀ : ℝ) ^ 2)]
          have hD2 : (D i : ℝ) ^ (-(1 / 8 : ℝ)) = ((D i : ℝ) ^ (1 / 8 : ℝ))⁻¹ := Real.rpow_neg hDpos.le _
          have hinvD : ((D i : ℝ) ^ 2)⁻¹ ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [hD2]; refine inv_anti₀ (Real.rpow_pos_of_pos hDpos _) ?_
            rw [show (D i : ℝ) ^ 2 = (D i : ℝ) ^ (2 : ℝ) by norm_cast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          calc (J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 4 / (D i : ℝ) ^ 2
              = ((J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 4) * ((D i : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
            _ ≤ ((J₀ : ℝ) ^ 2 * (Cw4 * (J₀ : ℝ) ^ Pw4)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hinvD (by positivity) (by positivity)
            _ = Cw4 * (J₀ : ℝ) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [pow_add]; ring
            _ ≤ Cw4 * ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCw4_nn) (by positivity)
                exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ0_leK _).trans (pow_le_pow_right₀ hK_ge1 (le_max_right _ _))
        have hterm3 : (Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * factoryOccTol L.N i) ≤
            ((Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) * ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          unfold factoryOccTol
          have h1_le : (1 : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) := one_le_pow₀ hK_ge1
          have hD_nn : 0 ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
          have hF_nn : 0 ≤ (Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4 := by positivity
          calc (Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * (D i : ℝ) ^ (-(1 / 8 : ℝ)))
              = ((Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) * (1 * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by ring
            _ ≤ ((Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) *
                  (((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hD_nn) hF_nn
            _ = _ := by ring
        linarith
      have hpt_diff : ∀ idx : HeadIdx4 h,
          ‖cellFourCycleCoord hl hJ₀ hJ w.2.2 Y_mat idx - modelFourCycleCoord hl (D := 2 ^ L.N i) hJ nBar m h idx‖ ≤
            C_dress * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 *
              ((1 + Cw4 + (Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) *
                ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := fun idx => by
        rw [cellFourCycleCoord_raw_eq_wordTrace_sum hl hJ₀ hJ hJ₀D w.2.2 Q₀ w.2.1 idx]
        unfold modelFourCycleCoord
        simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ u₀ : Fin J₀ × Fin J, ‖_‖
            ≤ ∑ _u₀ : Fin J₀ × Fin J, ∑ _u₁ : Fin J₀ × Fin J, ∑ _u₂ : Fin J₀ × Fin J, ∑ _u₃ : Fin J₀ × Fin J,
                (C_dress * ((h : ℝ) + 1) ^ 8 *
                  ((1 + Cw4 + (Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) *
                    ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)))) := by
              refine Finset.sum_le_sum fun u₀ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₁ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₂ _ =>
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun u₃ _ => ?_)))
              rw [norm_mul]
              exact mul_le_mul (hsingle_dress idx u₀ u₁ u₂ u₃) (hword_tot u₀ u₁ u₂ u₃) (norm_nonneg _) (by positivity)
          _ = _ := by simp; ring
      refine h1.trans ((hhs_of_pt _ (by positivity) hpt_diff).trans ?_)
      have hhh : ((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 8 ≤ ((h : ℝ) + 1) ^ P_h := by
        rw [← pow_add]; exact pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
      have hKK : ((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := by
        rw [← pow_add]; exact pow_le_pow_right₀ hK_ge1 (by dsimp only [P_K]; omega)
      have hrew : ((h : ℝ) + 1) ^ (4 * s + 4) *
          (C_dress * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 *
            ((1 + Cw4 + (Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) *
              ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2)) * (D i : ℝ) ^ (-(1 / 8 : ℝ)))) =
          C_dress * (1 + Cw4 + (Fintype.card (RootedCactus 4) : ℝ) * 4 * M_cum ^ 4) *
            ((((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 8) *
              (((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) * (J : ℝ)) ^ (max 0 (Pw4 + 2))) * (D i : ℝ) ^ (-(1 / 8 : ℝ))) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul hhh hKK (by positivity) (by positivity))
        (by positivity)) (by positivity)
    dsimp only [B_good, C_good]; simp only [pow_zero, mul_one]; linarith
  have hbad_pt : ∀ w, ‖f w‖ ≤ B_bad := fun w => by
    have hs_bd := (hB_bd hN1 hJ₀ hJ (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ h w (ξ := 0) (by simp [(chartFixedRadius_pos A_star G_star).le])).1
    have hpow_h : ((h : ℝ) + 1) ^ (4 * s + 8) ≤ ((h : ℝ) + 1) ^ P_h := pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
    have h1 : ‖sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0‖ ≤
        C_B * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ 4) := by
      refine hs_bd.trans ?_
      calc C_B * ((h : ℝ) + 1) ^ (4 * s + 8)
          ≤ C_B * ((h : ℝ) + 1) ^ P_h := mul_le_mul_of_nonneg_left hpow_h hCB_pos.le
        _ ≤ C_B * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK_ge1)) hCB_pos.le
    calc ‖f w‖ ≤ ‖sampleFourCycle hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0‖ + ‖modVec‖ :=
          norm_sub_le _ _
      _ ≤ B_bad := by dsimp only [B_bad]; linarith [hmod_norm]
  have hCg_nn : 0 ≤ C_good := by
    have hCG_nn : 0 ≤ C_G := mul_nonneg ((nativeG4_chebRep hl).norm_nonneg (chebR_pos hl).le) (by positivity)
    dsimp only [C_good]; positivity
  refine (norm_integral_le_good_bad hint G (by dsimp only [B_good]; positivity) hgood_pt hbad_pt).trans_eq ?_
  dsimp only [B_good, B_bad, G, Set.compl_def]; rfl

/-- Exact polarization identity for `measGamma`. -/
theorem measGamma_polarization {C : Type*} [DecidableEq C]
    (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
    (D : ℝ) (Z₁ Z₂ : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    4 * measGamma E D Z₁ Z₂ u v =
      measGamma E D (Z₁ + Z₂) (Z₁ + Z₂) u v - measGamma E D (Z₁ - Z₂) (Z₁ - Z₂) u v := by
  unfold measGamma
  by_cases h : u ≠ v ∧ 0 < prescribedMass E D u v
  · rw [if_pos h, if_pos h, if_pos h]
    have hadd : Joint.rows (Z₁ + Z₂) u v = Joint.rows Z₁ u v + Joint.rows Z₂ u v := by ext i j; simp [Joint.rows]
    have hsub : Joint.rows (Z₁ - Z₂) u v = Joint.rows Z₁ u v - Joint.rows Z₂ u v := by ext i j; simp [Joint.rows]
    have hconj : (hsInner (Joint.rows Z₂ u v) (Joint.rows Z₁ u v)).re =
        (hsInner (Joint.rows Z₁ u v) (Joint.rows Z₂ u v)).re := by
      unfold hsInner
      have htr : ((Joint.rows Z₂ u v)ᴴ * Joint.rows Z₁ u v).trace =
          star (((Joint.rows Z₁ u v)ᴴ * Joint.rows Z₂ u v).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [htr, Complex.star_def, Complex.conj_re]
    have hexp_add : hsInner (Joint.rows (Z₁ + Z₂) u v) (Joint.rows (Z₁ + Z₂) u v) =
        hsInner (Joint.rows Z₁ u v) (Joint.rows Z₁ u v) + hsInner (Joint.rows Z₁ u v) (Joint.rows Z₂ u v) +
        hsInner (Joint.rows Z₂ u v) (Joint.rows Z₁ u v) + hsInner (Joint.rows Z₂ u v) (Joint.rows Z₂ u v) := by
      rw [hadd]; unfold hsInner
      simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]; ring
    have hexp_sub : hsInner (Joint.rows (Z₁ - Z₂) u v) (Joint.rows (Z₁ - Z₂) u v) =
        hsInner (Joint.rows Z₁ u v) (Joint.rows Z₁ u v) - hsInner (Joint.rows Z₁ u v) (Joint.rows Z₂ u v) -
        hsInner (Joint.rows Z₂ u v) (Joint.rows Z₁ u v) + hsInner (Joint.rows Z₂ u v) (Joint.rows Z₂ u v) := by
      rw [hsub]; unfold hsInner
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]; ring
    rw [hexp_add, hexp_sub]
    simp only [Complex.add_re, Complex.sub_re, hconj]
    ring
  · simp [if_neg h]

/-- Symmetry defect of `(modelGammaBilin χ ξ u v).re` from Hermitian length-6 trace reversal `wordTrace_six_conj`. -/
theorem modelGammaBilin_symm_diff_le (published : MeckesMeckesCor17) {lam : ℝ} (hl : 0 < lam)
    {D J₀ J s h : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (hn₀ : 0 < D / J₀)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D))
    {Q₀ : CMatrix (Fin D) (Fin D)} (hQ₀ : Q₀.IsHermitian) {M : ℝ} (hM : 0 < M) (hQ : ‖Q₀‖ ≤ M)
    (χ ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let nCell : Fin J₀ × Fin J → ℝ := fun z => Joint.size (FibreOf sl z)
    let m := coarseMoment hJ₀D Q₀
    let K : ℝ := (Fintype.card (Fin J₀ × Fin J) : ℝ)
    let C_dress : ℝ := (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4
    |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
        ((modelGammaBilin hl (D := D) hJ nCell m χ ξ u v).re -
         (modelGammaBilin hl (D := D) hJ nCell m ξ χ u v).re)| ≤
      32 * C_dress ^ 2 * ((h : ℝ) + 1) ^ 16 * K ^ 4 *
        (wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2) * hsNorm s χ * hsNorm s ξ := by
  intro sl nCell m K C_dress
  haveI : IsProbabilityMeasure (coarseHaarMeasure D J₀) := coarseHaarMeasure_isProbability D J₀
  unfold modelGammaBilin
  by_cases hcond : u ≠ v ∧ 0 < nCell u / (D : ℝ) ∧ 0 < nCell v / (D : ℝ)
  · rw [if_pos hcond, if_pos hcond]
    have hpu : 0 < nCell u / (D : ℝ) := hcond.2.1
    have hpv : 0 < nCell v / (D : ℝ) := hcond.2.2
    have hnu : nCell u ≠ 0 := by intro h0; simp [h0] at hpu
    have hnv : nCell v ≠ 0 := by intro h0; simp [h0] at hpv
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hcancel : ∀ z : ℂ,
        (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          (16 * ((((nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ * z).re = 16 * z.re := fun z => by
      have h1 : 16 * ((((nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) : ℝ) : ℂ))⁻¹ * z =
          (((16 * ((nCell u / (D : ℝ)) * (nCell v / (D : ℝ)))⁻¹ : ℝ) : ℂ)) * z := by push_cast; ring
      rw [h1, Complex.re_ofReal_mul]; field_simp [hpu.ne', hpv.ne', hnu, hnv, hDne]
    rw [mul_sub, hcancel, hcancel, ← mul_sub]
    -- Reindex `(w, t) ↔ (w', t')` and conjugate the second sum!
    have hconj_re : ∀ a b : ℂ, a.re - b.re = (a - star b).re := fun a b => by
      simp [Complex.sub_re]
    rw [hconj_re, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    rw [show 32 * C_dress ^ 2 * ((h : ℝ) + 1) ^ 16 * K ^ 4 *
        (wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2) * hsNorm s χ * hsNorm s ξ =
      16 * (2 * C_dress ^ 2 * ((h : ℝ) + 1) ^ 16 * K ^ 4 *
        (wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2) * hsNorm s χ * hsNorm s ξ) by ring]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
    have hstar_sum : star (∑ w, ∑ t, ∑ t', ∑ w',
          star (cellDressedTensor hl hJ ξ u w' t' v) * cellDressedTensor hl hJ χ u w t v *
            geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) =
        ∑ w, ∑ t, ∑ t', ∑ w',
          star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
            star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v, .joint t, .joint w]) := by
      simp only [star_sum, star_mul', star_star]
      have hsw : ∀ (F : (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → (Fin J₀ × Fin J) → ℂ),
          (∑ w, ∑ t, ∑ t', ∑ w', F w t t' w') = ∑ w', ∑ t', ∑ t, ∑ w, F w t t' w' := fun F => by
        calc ∑ w, ∑ t, ∑ t', ∑ w', F w t t' w'
            = ∑ w, ∑ t, ∑ w', ∑ t', F w t t' w' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w, ∑ w', ∑ t, ∑ t', F w t t' w' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w', ∑ w, ∑ t, ∑ t', F w t t' w' := Finset.sum_comm
          _ = ∑ w', ∑ w, ∑ t', ∑ t, F w t t' w' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w', ∑ t', ∑ w, ∑ t, F w t t' w' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w', ∑ t', ∑ t, ∑ w, F w t t' w' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw]
      refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun t' _ =>
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => by ring
    rw [hstar_sum]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    have hmean_rev : ∀ w t t' w' : Fin J₀ × Fin J,
        ‖geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] -
          star (geodesicWordMean (D / J₀) nCell m [.joint u, .joint w', .joint t', .joint v, .joint t, .joint w])‖ ≤
          2 * (wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2) := fun w t t' w' => by
      let wl1 : List (WordFactor J₀ J) := [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']
      let wl2 : List (WordFactor J₀ J) := [.joint u, .joint w', .joint t', .joint v, .joint t, .joint w]
      have h1 := wordTrace_mean_sub_geodesic_le published hD hJ₀ hJ hn₀ hJ₀D hJD perm hM hQ wl1
      have h2 := wordTrace_mean_sub_geodesic_le published hD hJ₀ hJ hn₀ hJ₀D hJD perm hM hQ wl2
      have hconj_int : ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl1 x ∂coarseHaarMeasure D J₀ =
          star (∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl2 x ∂coarseHaarMeasure D J₀) := by
        have hpt : (fun x => wordTrace hJ₀ hJ hJ₀D perm Q₀ wl1 x) =
            fun x => Complex.conjCLE (wordTrace hJ₀ hJ hJ₀D perm Q₀ wl2 x) :=
          funext fun x => (wordTrace_six_conj hJ₀ hJ hJ₀D perm hQ₀ x u w' t' v t w).symm
        rw [hpt, Complex.conjCLE.integral_comp_comm]
        rfl
      have hsp : geodesicWordMean (D / J₀) nCell m wl1 - star (geodesicWordMean (D / J₀) nCell m wl2) =
          (geodesicWordMean (D / J₀) nCell m wl1 - ∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl1 x ∂coarseHaarMeasure D J₀) +
          star (∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl2 x ∂coarseHaarMeasure D J₀ - geodesicWordMean (D / J₀) nCell m wl2) := by
        rw [star_sub, ← hconj_int]; ring
      rw [hsp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev, norm_star]
      have h1' : ‖∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl1 x ∂coarseHaarMeasure D J₀ - geodesicWordMean (D / J₀) nCell m wl1‖ ≤
          wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2 := by simpa [wl1] using h1
      have h2' : ‖∫ x, wordTrace hJ₀ hJ hJ₀D perm Q₀ wl2 x ∂coarseHaarMeasure D J₀ - geodesicWordMean (D / J₀) nCell m wl2‖ ≤
          wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2 := by simpa [wl2] using h2
      linarith
    have hnn1 : 0 ≤ hsNorm s χ := hsNorm_nonneg s χ
    have hnn2 : 0 ≤ hsNorm s ξ := hsNorm_nonneg s ξ
    have hnn3 : 0 ≤ wordErrBound J₀ M 6 := wordErrBound_nonneg J₀ hM.le 6
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w : Fin J₀ × Fin J, ‖_‖
        ≤ ∑ _w : Fin J₀ × Fin J, ∑ _t : Fin J₀ × Fin J, ∑ _t' : Fin J₀ × Fin J, ∑ _w' : Fin J₀ × Fin J,
            ((C_dress * ((h : ℝ) + 1) ^ 8 * hsNorm s χ) * (C_dress * ((h : ℝ) + 1) ^ 8 * hsNorm s ξ) *
              (2 * (wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => ?_)))
          rw [norm_mul, norm_mul, norm_star]
          exact mul_le_mul (mul_le_mul (norm_cellDressedTensor_le hl hJ χ u w' t' v)
            (norm_cellDressedTensor_le hl hJ ξ u w t v) (norm_nonneg _) (by positivity))
            (hmean_rev w t t' w') (norm_nonneg _) (by positivity)
      _ = 2 * C_dress ^ 2 * ((h : ℝ) + 1) ^ 16 * K ^ 4 *
            (wordErrBound J₀ M 6 / ((D / J₀ : ℕ) : ℝ) ^ 2) * hsNorm s χ * hsNorm s ξ := by
          simp [K]; ring
    -- multiply by 16 outside
  · rw [if_neg hcond, if_neg hcond, _root_.sub_self, mul_zero, abs_zero]
    have hnn1 : 0 ≤ hsNorm s χ := hsNorm_nonneg s χ
    have hnn2 : 0 ≤ hsNorm s ξ := hsNorm_nonneg s ξ
    have hnn3 : 0 ≤ wordErrBound J₀ M 6 := wordErrBound_nonneg J₀ hM.le 6
    positivity

private theorem measDerivForm_sub_modelDerivForm_le
    {lam : ℝ} (hl : 0 < lam) (published : MeckesMeckesCor17)
    {D J₀ J s h P_K Pw4 Pw6 : ℕ} (hDnat : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hn0_pos : 0 < D / J₀) (hJ₀D : J₀ ∣ D) (hJD : J ∣ D)
    (perm : Equiv.Perm (Fin D))
    (Q₀ : Matrix (Fin D) (Fin D) ℂ) (hQ0_herm : Q₀.IsHermitian)
    {Mbar C_Z C_dress C_A Cw4 Cw6 : ℝ}
    (hMbar_pos : 0 < Mbar) (hQ0_norm : ‖Q₀‖ ≤ Mbar)
    (hCZ_pos : 0 < C_Z) (hCdress_nn : 0 ≤ C_dress) (hCA_nn : 0 ≤ C_A)
    (hCw4_nn : 0 ≤ Cw4) (hCw6_nn : 0 ≤ Cw6)
    (hCw6 : wordErrBound J₀ Mbar 6 ≤ Cw6 * (J₀ : ℝ) ^ Pw6)
    (hPK : 2 + (6 + max Pw4 Pw6 + 2) ≤ P_K)
    (Q_base : Matrix (Σ u, FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u)
      (Σ u, FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) ℂ)
    (Q_mat : Matrix (Fin D) (Fin D) ℂ)
    (nCell : Fin J₀ × Fin J → ℝ)
    (hnCell_eq : nCell = fun u => Joint.size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u))
    (hnCell_nn : ∀ u, 0 ≤ nCell u / (D : ℝ))
    (hnCell_le1 : ∀ u, nCell u / (D : ℝ) ≤ 1)
    (hDpos : (0 : ℝ) < (D : ℝ)) (hD1 : (1 : ℝ) ≤ (D : ℝ))
    (hn0_eq : ((D / J₀ : ℕ) : ℝ) = (D : ℝ) / (J₀ : ℝ))
    (hK_eq : (Fintype.card (Fin J₀ × Fin J) : ℝ) = (J₀ : ℝ) * (J : ℝ))
    (hK_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) * (J : ℝ))
    (hJ0_leK : (J₀ : ℝ) ≤ (J₀ : ℝ) * (J : ℝ))
    (hA_diff : ∀ (η : HsHead s h) (u v : Fin J₀ × Fin J),
      ‖measA (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)) (D : ℝ) Q_base
          (asBlocks (jointSlot D J₀ J hJ₀ hJ perm) (chartTangent hl hJ₀ hJ perm η.toSub.val Q_mat)) u v -
        modelAMat hl (D := D) hJ nCell (coarseMoment hJ₀D Q₀) η.toSub.val u v‖ ≤
      (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
        ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) * (D : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖)
    (hG_diag_diff : ∀ (η : HsHead s h) (u v : Fin J₀ × Fin J),
      |measGamma (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)) (D : ℝ)
          (asBlocks (jointSlot D J₀ J hJ₀ hJ perm) (chartTangent hl hJ₀ hJ perm η.toSub.val Q_mat))
          (asBlocks (jointSlot D J₀ J hJ₀ hJ perm) (chartTangent hl hJ₀ hJ perm η.toSub.val Q_mat)) u v -
        (modelGammaMat hl (D := D) hJ nCell (coarseMoment hJ₀D Q₀) η.toSub.val u v).re| ≤
      (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 16 * C_dress ^ 2 * (1 + Cw6)) *
        ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) * (D : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ ^ 2)
    (hA_mag : ∀ (η : HsHead s h) (u v : Fin J₀ × Fin J),
      ‖measA (FibreOf (jointSlot D J₀ J hJ₀ hJ perm)) (D : ℝ) Q_base
          (asBlocks (jointSlot D J₀ J hJ₀ hJ perm) (chartTangent hl hJ₀ hJ perm η.toSub.val Q_mat)) u v‖ ≤
        C_A * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D : ℝ) ^ (6 / 64 : ℝ) * ‖η‖ ∧
      ‖modelAMat hl (D := D) hJ nCell (coarseMoment hJ₀D Q₀) η.toSub.val u v‖ ≤
        C_A * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D : ℝ) ^ (6 / 64 : ℝ) * ‖η‖)
    (hCdress_def : C_dress = (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4)
    (χ ξ : HsHead s h) :
    let sl := jointSlot D J₀ J hJ₀ hJ perm
    let Z_χ := asBlocks sl (chartTangent hl hJ₀ hJ perm χ.toSub.val Q_mat)
    let Z_ξ := asBlocks sl (chartTangent hl hJ₀ hJ perm ξ.toSub.val Q_mat)
    |(∑ u, ∑ v, (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          (measGamma (FibreOf sl) (D : ℝ) Z_χ Z_ξ u v -
            (star (measA (FibreOf sl) (D : ℝ) Q_base Z_χ u v) * measA (FibreOf sl) (D : ℝ) Q_base Z_ξ u v).re)) -
        modelDerivForm hl (D := D) hJ nCell (coarseMoment hJ₀D Q₀) χ.toSub.val ξ.toSub.val| ≤
      (12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 32 * C_dress ^ 2 * (1 + Cw6) + 16 * C_dress ^ 2 * Cw6 +
        8 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4))) *
        (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖ := by
  intro sl Z_χ Z_ξ
  let m := coarseMoment hJ₀D Q₀
  by_cases hχ0 : χ = 0
  · subst hχ0
    have hZ0 : Z_χ = 0 := by dsimp only [Z_χ]; rw [HsHead.zero_toSub]; simp [chartTangent_zero, asBlocks]
    have hG0 : ∀ u v, measGamma (FibreOf sl) (D : ℝ) Z_χ Z_ξ u v = 0 := fun u v => by
      rw [hZ0]; unfold measGamma hsInner Joint.rows; simp
    have hA0 : ∀ u v, measA (FibreOf sl) (D : ℝ) Q_base Z_χ u v = 0 := fun u v => by
      rw [hZ0]; unfold measA projCoeff hsInner Joint.rows; simp
    have hm0 : modelDerivForm hl (D := D) hJ nCell (coarseMoment hJ₀D Q₀) (0 : HsHead s h).toSub.val ξ.toSub.val = 0 := by
      have := modelDerivForm_smulL hl (D := D) hJ nCell m 0 (0 : HsHead s h).toSub.val ξ.toSub.val
      simpa [m] using this
    simp_rw [hG0, hA0, hm0]; simp
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have hZ0 : Z_ξ = 0 := by dsimp only [Z_ξ]; rw [HsHead.zero_toSub]; simp [chartTangent_zero, asBlocks]
    have hG0 : ∀ u v, measGamma (FibreOf sl) (D : ℝ) Z_χ Z_ξ u v = 0 := fun u v => by
      rw [hZ0]; unfold measGamma hsInner Joint.rows; simp
    have hA0 : ∀ u v, measA (FibreOf sl) (D : ℝ) Q_base Z_ξ u v = 0 := fun u v => by
      rw [hZ0]; unfold measA projCoeff hsInner Joint.rows; simp
    have hm0 : modelDerivForm hl (D := D) hJ nCell (coarseMoment hJ₀D Q₀) χ.toSub.val (0 : HsHead s h).toSub.val = 0 := by
      have := modelDerivForm_smulR hl (D := D) hJ nCell m 0 χ.toSub.val (0 : HsHead s h).toSub.val
      simpa [m] using this
    simp_rw [hG0, hA0, hm0]; simp
  have hχp : 0 < ‖χ‖ := norm_pos_iff.mpr hχ0
  have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  let uχ : HsHead s h := ‖χ‖⁻¹ • χ
  let uξ : HsHead s h := ‖ξ‖⁻¹ • ξ
  have huχ : ‖uχ‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hχp), inv_mul_cancel₀ hχp.ne']
  have huξ : ‖uξ‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξp), inv_mul_cancel₀ hξp.ne']
  have hnorm_pm : ‖uχ + uξ‖ ^ 2 + ‖uχ - uξ‖ ^ 2 ≤ 8 := by
    have h1 : ‖uχ + uξ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [huχ, huξ]; norm_num)
    have h2 : ‖uχ - uξ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [huχ, huξ]; norm_num)
    nlinarith [norm_nonneg (uχ + uξ), norm_nonneg (uχ - uξ)]
  have hscale : ∀ (u v : Fin J₀ × Fin J),
      (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
        ((measGamma (FibreOf sl) (D : ℝ) Z_χ Z_ξ u v -
          (star (measA (FibreOf sl) (D : ℝ) Q_base Z_χ u v) * measA (FibreOf sl) (D : ℝ) Q_base Z_ξ u v).re) -
         ((modelGammaBilin hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val u v).re -
          (star (modelAMat hl (D := D) hJ nCell m χ.toSub.val u v) *
           modelAMat hl (D := D) hJ nCell m ξ.toSub.val u v).re)) =
      (‖χ‖ * ‖ξ‖) * ((nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
        ((measGamma (FibreOf sl) (D : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
          (star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
           measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v).re) -
         ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
          (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
           modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v).re))) := fun u v => by
    have hχ_eq : χ.toSub.val = ‖χ‖ • uχ.toSub.val := by
      ext k; simp only [uχ, HsHead.smul_toSub, Submodule.coe_smul, Pi.smul_apply,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hχp.ne',
        Complex.ofReal_one, one_mul]
    have hξ_eq : ξ.toSub.val = ‖ξ‖ • uξ.toSub.val := by
      ext k; simp only [uξ, HsHead.smul_toSub, Submodule.coe_smul, Pi.smul_apply,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hξp.ne',
        Complex.ofReal_one, one_mul]
    have hZχ_s : Z_χ = (‖χ‖ : ℂ) • asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat) := by
      dsimp only [Z_χ]; rw [hχ_eq, chartTangent_smul_real]; ext p q; simp [asBlocks]
    have hZξ_s : Z_ξ = (‖ξ‖ : ℂ) • asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat) := by
      dsimp only [Z_ξ]; rw [hξ_eq, chartTangent_smul_real]; ext p q; simp [asBlocks]
    have hG_s : measGamma (FibreOf sl) (D : ℝ) Z_χ Z_ξ u v =
        (‖χ‖ * ‖ξ‖) * measGamma (FibreOf sl) (D : ℝ)
          (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
          (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v := by
      rw [hZχ_s, hZξ_s]; unfold measGamma hsInner
      split_ifs
      · have hr1 : Joint.rows ((‖χ‖ : ℂ) • asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v =
            (‖χ‖ : ℂ) • Joint.rows (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v := by ext a b; simp [Joint.rows]
        have hr2 : Joint.rows ((‖ξ‖ : ℂ) • asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v =
            (‖ξ‖ : ℂ) • Joint.rows (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v := by ext a b; simp [Joint.rows]
        rw [hr1, hr2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
      · ring
    have hA_s : ∀ (r : ℝ) (Z : Matrix (Σ z, FibreOf sl z) (Σ z, FibreOf sl z) ℂ),
        measA (FibreOf sl) (D : ℝ) Q_base ((r : ℂ) • Z) u v = (r : ℂ) * measA (FibreOf sl) (D : ℝ) Q_base Z u v := fun r Z => by
      unfold measA projCoeff hsInner; split_ifs
      · have hr : Joint.rows ((r : ℂ) • Z) u v = (r : ℂ) • Joint.rows Z u v := by ext a b; simp [Joint.rows]
        rw [hr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
      · ring
    rw [hG_s, hZχ_s, hZξ_s, hA_s, hA_s, hχ_eq, hξ_eq, modelGammaBilin_smulL, modelGammaBilin_smulR,
      modelAMat_smul_real, modelAMat_smul_real]
    have hstarR : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
    simp only [StarMul.star_mul, hstarR]
    rw [mul_comm (star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v)) (‖χ‖ : ℂ),
      mul_comm (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v)) (‖χ‖ : ℂ)]
    have hc1 : ((‖χ‖ : ℂ) * star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v)) *
        ((‖ξ‖ : ℂ) * measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v) =
        (((‖χ‖ * ‖ξ‖ : ℝ) : ℂ)) * (star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
          measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v) := by
      push_cast; ring
    have hc2 : ((‖χ‖ : ℂ) * star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v)) *
        ((‖ξ‖ : ℂ) * modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v) =
        (((‖χ‖ * ‖ξ‖ : ℝ) : ℂ)) * (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
          modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v) := by push_cast; ring
    have hmg : ((‖χ‖ : ℂ) * ((‖ξ‖ : ℂ) * modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v)).re =
        (‖χ‖ * ‖ξ‖) * (modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re := by
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [hc1, hc2, hmg, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hrew_sum : (∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J, (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
        (measGamma (FibreOf sl) (D : ℝ) Z_χ Z_ξ u v -
          (star (measA (FibreOf sl) (D : ℝ) Q_base Z_χ u v) * measA (FibreOf sl) (D : ℝ) Q_base Z_ξ u v).re)) -
      modelDerivForm hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val =
      (‖χ‖ * ‖ξ‖) * ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
        (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          ((measGamma (FibreOf sl) (D : ℝ)
              (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
              (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
            (star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
             measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v).re) -
           ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
            (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
             modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v).re)) := by
    unfold modelDerivForm
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_sub, hscale u v]
  rw [hrew_sum, abs_mul, abs_of_pos (mul_pos hχp hξp)]
  have hent : ∀ u v : Fin J₀ × Fin J,
      |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
        ((measGamma (FibreOf sl) (D : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
          (star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
           measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v).re) -
         ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
          (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
           modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v).re))| ≤
      (12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 32 * C_dress ^ 2 * (1 + Cw6) + 16 * C_dress ^ 2 * Cw6 +
        8 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4))) *
        (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := fun u v => by
    have hp_le1 : nCell u / (D : ℝ) * (nCell v / (D : ℝ)) ≤ 1 :=
      (mul_le_mul (hnCell_le1 u) (hnCell_le1 v) (hnCell_nn v) zero_le_one).trans_eq (one_mul 1)
    have hp_nn : 0 ≤ nCell u / (D : ℝ) * (nCell v / (D : ℝ)) := mul_nonneg (hnCell_nn u) (hnCell_nn v)
    have hG_ent : |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
        (measGamma (FibreOf sl) (D : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
          (modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re)| ≤
        (12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 32 * C_dress ^ 2 * (1 + Cw6) + 16 * C_dress ^ 2 * Cw6) *
          (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
      let Zp := asBlocks sl (chartTangent hl hJ₀ hJ perm (uχ + uξ).toSub.val Q_mat)
      let Zm := asBlocks sl (chartTangent hl hJ₀ hJ perm (uχ - uξ).toSub.val Q_mat)
      have hZp_eq : asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat) +
          asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat) = Zp := by
        dsimp only [Zp]; rw [HsHead.add_toSub, Submodule.coe_add, chartTangent_add]; ext a b; simp [asBlocks]
      have hZm_eq : asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat) -
          asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat) = Zm := by
        dsimp only [Zm]
        have hsub : (uχ - uξ).toSub.val = uχ.toSub.val + (-1 : ℝ) • uξ.toSub.val := by ext k; simp [sub_eq_add_neg]
        rw [hsub, chartTangent_add, chartTangent_smul_real]; ext a b; simp [asBlocks, sub_eq_add_neg]
      have hpol1 := measGamma_polarization (FibreOf sl) (D : ℝ)
        (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
        (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v
      rw [hZp_eq, hZm_eq] at hpol1
      have hpol2 := modelGammaBilin_polarization_symm hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v
      have hsplit : measGamma (FibreOf sl) (D : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
          (modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re =
          (1 / 4 : ℝ) * ((measGamma (FibreOf sl) (D : ℝ) Zp Zp u v -
              (modelGammaMat hl (D := D) hJ nCell m (uχ + uξ).toSub.val u v).re) -
            (measGamma (FibreOf sl) (D : ℝ) Zm Zm u v -
              (modelGammaMat hl (D := D) hJ nCell m (uχ - uξ).toSub.val u v).re)) -
          (1 / 2 : ℝ) * ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
            (modelGammaBilin hl (D := D) hJ nCell m uξ.toSub.val uχ.toSub.val u v).re) := by
        have hp_eq : (uχ + uξ).toSub.val = uχ.toSub.val + uξ.toSub.val := rfl
        have hm_eq : (uχ - uξ).toSub.val = uχ.toSub.val - uξ.toSub.val := rfl
        rw [hp_eq, hm_eq]; linarith
      rw [hsplit, mul_sub]
      have hp_bd := hG_diag_diff (uχ + uξ) u v
      have hm_bd' := hG_diag_diff (uχ - uξ) u v
      have hsym := modelGammaBilin_symm_diff_le published hl hDnat hJ₀ hJ hn0_pos hJ₀D hJD perm hQ0_herm
        hMbar_pos hQ0_norm uχ.toSub.val uξ.toSub.val u v (s := s)
      dsimp only at hsym
      have hn_u : Joint.size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) = nCell u := (congrFun hnCell_eq u).symm
      have hn_v : Joint.size (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) v) = nCell v := (congrFun hnCell_eq v).symm
      rw [← hnCell_eq, hn_u, hn_v, ← hCdress_def] at hsym
      simp only [← HsHead.norm_def, huχ, huξ, mul_one] at hsym
      have hsym' : (1 / 2 : ℝ) * |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
           (modelGammaBilin hl (D := D) hJ nCell m uξ.toSub.val uχ.toSub.val u v).re)| ≤
          16 * C_dress ^ 2 * Cw6 * (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
        have hinvD : ((D : ℝ) ^ 2)⁻¹ ≤ (D : ℝ) ^ (-(1 / 64 : ℝ)) := by
          rw [Real.rpow_neg hDpos.le]; refine inv_anti₀ (Real.rpow_pos_of_pos hDpos _) ?_
          rw [show (D : ℝ) ^ 2 = (D : ℝ) ^ (2 : ℝ) by norm_cast]
          exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        have hw_bd : wordErrBound J₀ Mbar 6 / ((D / J₀ : ℕ) : ℝ) ^ 2 ≤
            Cw6 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ)) := by
          rw [hn0_eq, div_pow, div_div_eq_mul_div, mul_comm _ ((J₀ : ℝ) ^ 2), div_eq_mul_inv]
          calc ((J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 6) * ((D : ℝ) ^ 2)⁻¹
              ≤ ((J₀ : ℝ) ^ 2 * (Cw6 * (J₀ : ℝ) ^ Pw6)) * (D : ℝ) ^ (-(1 / 64 : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hCw6 (sq_nonneg _)) hinvD (by positivity) (by positivity)
            _ = Cw6 * (J₀ : ℝ) ^ (Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ)) := by rw [pow_add]; ring
            _ ≤ Cw6 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ0_leK _) hCw6_nn) (by positivity)
        have hKpow : ((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hK_ge1 (by omega)
        calc (1 / 2 : ℝ) * |_|
            ≤ (1 / 2 : ℝ) * (32 * C_dress ^ 2 * ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 *
                (Cw6 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ)))) := by
              rw [hK_eq] at hsym
              exact mul_le_mul_of_nonneg_left (hsym.trans (mul_le_mul_of_nonneg_left hw_bd (by positivity))) (by norm_num)
          _ = 16 * C_dress ^ 2 * Cw6 * (((h : ℝ) + 1) ^ 16 *
                (((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2)) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by ring
          _ ≤ _ := by gcongr
      have hD8 : (D : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (D : ℝ) ^ (-(1 / 64 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have hK6p : ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) :=
        pow_le_pow_right₀ hK_ge1 (by omega)
      have hpart1 : |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          ((1 / 4 : ℝ) * ((measGamma (FibreOf sl) (D : ℝ) Zp Zp u v -
              (modelGammaMat hl (D := D) hJ nCell m (uχ + uξ).toSub.val u v).re) -
            (measGamma (FibreOf sl) (D : ℝ) Zm Zm u v -
              (modelGammaMat hl (D := D) hJ nCell m (uχ - uξ).toSub.val u v).re)))| ≤
          (12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 32 * C_dress ^ 2 * (1 + Cw6)) *
            (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
        rw [abs_mul, abs_of_nonneg hp_nn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have hsub_le := (abs_sub _ _).trans (add_le_add hp_bd hm_bd')
        have hfac : (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 16 * C_dress ^ 2 * (1 + Cw6)) *
              ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) * (D : ℝ) ^ (-(1 / 8 : ℝ)) * ‖uχ + uξ‖ ^ 2 +
            (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 16 * C_dress ^ 2 * (1 + Cw6)) *
              ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) * (D : ℝ) ^ (-(1 / 8 : ℝ)) * ‖uχ - uξ‖ ^ 2 =
            (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 16 * C_dress ^ 2 * (1 + Cw6)) *
              ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) * (D : ℝ) ^ (-(1 / 8 : ℝ)) *
              (‖uχ + uξ‖ ^ 2 + ‖uχ - uξ‖ ^ 2) := by ring
        rw [hfac] at hsub_le
        calc _ ≤ 1 * ((1 / 4 : ℝ) * ((6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 16 * C_dress ^ 2 * (1 + Cw6)) *
              ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ)) * 8)) :=
            mul_le_mul hp_le1 (mul_le_mul_of_nonneg_left (hsub_le.trans (by gcongr)) (by norm_num)) (by positivity) zero_le_one
          _ = _ := by ring
      have hpart2 : |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          ((1 / 2 : ℝ) * ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
            (modelGammaBilin hl (D := D) hJ nCell m uξ.toSub.val uχ.toSub.val u v).re))| =
          (1 / 2 : ℝ) * |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
            ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
             (modelGammaBilin hl (D := D) hJ nCell m uξ.toSub.val uχ.toSub.val u v).re)| := by
        let dG : ℝ := (modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
          (modelGammaBilin hl (D := D) hJ nCell m uξ.toSub.val uχ.toSub.val u v).re
        change |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) * ((1 / 2 : ℝ) * dG)| =
          (1 / 2 : ℝ) * |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) * dG|
        rw [show (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) * ((1 / 2 : ℝ) * dG) =
          (1 / 2 : ℝ) * ((nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) * dG) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (abs_sub _ _).trans (by rw [hpart2]; linarith)
    have hAA_ent : |(nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
        ((star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
          measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v).re -
         (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
          modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v).re)| ≤
        8 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
          (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
      rw [abs_mul, abs_of_nonneg hp_nn, ← Complex.sub_re]
      have htel : star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
            measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
          star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
            modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v =
          star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v -
            modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
            measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v +
          star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
            (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
              modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v) := by rw [star_sub]; ring
      have hnorm_t : ‖star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
            measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
          star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
            modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v‖ ≤
          2 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
            (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
        rw [htel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_star, norm_mul, norm_star]
        have hd1 := hA_diff uχ u v; rw [huχ, mul_one] at hd1
        have hd2 := hA_diff uξ u v; rw [huξ, mul_one] at hd2
        have hm1 := (hA_mag uξ u v).1; rw [huξ, mul_one] at hm1
        have hm2 := (hA_mag uχ u v).2; rw [huχ, mul_one] at hm2
        have hD_c : (D : ℝ) ^ (-(1 / 8 : ℝ)) * (D : ℝ) ^ (6 / 64 : ℝ) ≤ (D : ℝ) ^ (-(1 / 64 : ℝ)) := by
          rw [← Real.rpow_add hDpos]; exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        have hK_c : ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) * ((J₀ : ℝ) * (J : ℝ)) ^ 2 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hK_ge1 (by omega)
        have ht_each : ((4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
            ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) * (D : ℝ) ^ (-(1 / 8 : ℝ))) *
          (C_A * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D : ℝ) ^ (6 / 64 : ℝ)) ≤
          C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
            (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
          have hrew : ((4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
              ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) * (D : ℝ) ^ (-(1 / 8 : ℝ))) *
              (C_A * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D : ℝ) ^ (6 / 64 : ℝ)) =
              C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
              (((h : ℝ) + 1) ^ 16 * (((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) * ((J₀ : ℝ) * (J : ℝ)) ^ 2) *
                ((D : ℝ) ^ (-(1 / 8 : ℝ)) * (D : ℝ) ^ (6 / 64 : ℝ))) := by ring
          rw [hrew]; gcongr
        have h1m := (mul_le_mul hd1 hm1 (norm_nonneg _) (by positivity)).trans ht_each
        have h2m := ((mul_le_mul hm2 hd2 (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)).trans ht_each
        linarith
      calc _ ≤ 1 * (2 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
            (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ)))) :=
          mul_le_mul hp_le1 ((Complex.abs_re_le_norm _).trans hnorm_t) (abs_nonneg _) zero_le_one
        _ ≤ _ := by
          have hnn : 0 ≤ C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
              (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by positivity
          linarith
    have hsp_ab : (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
        ((measGamma (FibreOf sl) (D : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
          (star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
           measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v).re) -
         ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
          (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
           modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v).re)) =
        (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          (measGamma (FibreOf sl) (D : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
           (modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re) -
        (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          ((star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
            measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v).re -
           (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
            modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v).re) := by ring
    rw [hsp_ab]; exact (abs_sub _ _).trans (by linarith)
  have hsum_ent : ∑ u : Fin J₀ × Fin J, |∑ v : Fin J₀ × Fin J,
        (nCell u / (D : ℝ)) * (nCell v / (D : ℝ)) *
          ((measGamma (FibreOf sl) (D : ℝ)
              (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat))
              (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v -
            (star (measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uχ.toSub.val Q_mat)) u v) *
             measA (FibreOf sl) (D : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ perm uξ.toSub.val Q_mat)) u v).re) -
           ((modelGammaBilin hl (D := D) hJ nCell m uχ.toSub.val uξ.toSub.val u v).re -
            (star (modelAMat hl (D := D) hJ nCell m uχ.toSub.val u v) *
             modelAMat hl (D := D) hJ nCell m uξ.toSub.val u v).re))| ≤
      (12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 32 * C_dress ^ 2 * (1 + Cw6) + 16 * C_dress ^ 2 * Cw6 +
        8 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4))) *
        (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
    refine (Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v _ => hent u v)).trans ?_
    calc ∑ _u : Fin J₀ × Fin J, ∑ _v : Fin J₀ × Fin J,
            ((12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 32 * C_dress ^ 2 * (1 + Cw6) + 16 * C_dress ^ 2 * Cw6 +
              8 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4))) *
              (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2) * (D : ℝ) ^ (-(1 / 64 : ℝ))))
        = (12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 32 * C_dress ^ 2 * (1 + Cw6) + 16 * C_dress ^ 2 * Cw6 +
              8 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4))) *
            (((h : ℝ) + 1) ^ 16 * (((J₀ : ℝ) * (J : ℝ)) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + max Pw4 Pw6 + 2)) * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
          simp; ring
      _ ≤ (12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 32 * C_dress ^ 2 * (1 + Cw6) + 16 * C_dress ^ 2 * Cw6 +
              8 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4))) *
            (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D : ℝ) ^ (-(1 / 64 : ℝ))) := by
          rw [← pow_add]
          have hKp : ((J₀ : ℝ) * (J : ℝ)) ^ (2 + (6 + max Pw4 Pw6 + 2)) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K :=
            pow_le_pow_right₀ hK_ge1 hPK
          gcongr
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_ent) (mul_pos hχp hξp).le).trans_eq (by ring)

private theorem modelDerivForm_nCell_sub_nBar_le
    {lam : ℝ} (hl : 0 < lam) {D J₀ J s h P_K : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hD_eq : D = J₀ * (D / J₀)) (hDpos : (0 : ℝ) < (D : ℝ)) (hD1 : (1 : ℝ) ≤ (D : ℝ))
    (hK_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) * (J : ℝ)) (hPK : 6 ≤ P_K)
    (nCell nBar : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    {M_cum εOcc nStar C_dress : ℝ} (hMcum1 : 1 ≤ M_cum)
    (hocc_nn : 0 ≤ εOcc) (hocc_le1 : εOcc ≤ 1)
    (hocc_leD : εOcc ≤ (D : ℝ) ^ (-(1 / 64 : ℝ)))
    (hD_comb : (D : ℝ) ^ (6 / 64 : ℝ) * εOcc ≤ (D : ℝ) ^ (-(1 / 64 : ℝ)))
    (hnStar_pos : 0 < nStar) (hCdress_def : C_dress = (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4)
    (hCdress_nn : 0 ≤ C_dress)
    (hsize : ∀ u, nStar ≤ nCell u) (hnBar_ge : ∀ u, nStar ≤ nBar u)
    (hnCell_nn : ∀ u, 0 ≤ nCell u / (D : ℝ)) (hnCell_le1 : ∀ u, nCell u / (D : ℝ) ≤ 1)
    (hnBar_nn : ∀ u, 0 ≤ nBar u / (D : ℝ)) (hnBar_le1 : ∀ u, nBar u / (D : ℝ) ≤ 1)
    (hocc : ∀ u, |nCell u - nBar u| ≤ εOcc * nBar u)
    (hp_diff : ∀ u, |nCell u / (D : ℝ) - nBar u / (D : ℝ)| ≤ εOcc)
    (hinv_of_ge : ∀ {a b : ℝ}, nStar / (D : ℝ) ≤ a → nStar / (D : ℝ) ≤ b → (a * b)⁻¹ ≤ (D : ℝ) ^ (6 / 64 : ℝ))
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (hm_bd : ∀ (r : ℕ), r ≤ 6 → ∀ α : Fin r → Fin J₀, ‖normCumulantArray J₀ m r α‖ ≤ M_cum)
    (hgeod_bd : ∀ {k : ℕ}, k + 1 ≤ 6 → ∀ (nTbl : Fin J₀ × Fin J → ℝ),
      (∀ z, 0 ≤ nTbl z / (D : ℝ)) → (∀ z, nTbl z / (D : ℝ) ≤ 1) →
      ∀ (u : Fin (k + 1) → Fin J₀ × Fin J),
        ‖geodesicWordMean (D / J₀) nTbl m (List.ofFn fun r => WordFactor.joint (u r))‖ ≤
          (Fintype.card (RootedCactus (k + 1)) : ℝ) * M_cum ^ (k + 1))
    (χ ξ : HsHead s h) :
    |modelDerivForm hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val -
        modelDerivForm hl (D := D) hJ nBar m χ.toSub.val ξ.toSub.val| ≤
      (16 * C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) +
        64 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 * 12) *
        (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖ := by
  have hrew2 : modelDerivForm hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val -
      modelDerivForm hl (D := D) hJ nBar m χ.toSub.val ξ.toSub.val =
      ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
        ((nCell u / (D : ℝ) * (nCell v / (D : ℝ))) *
          ((modelGammaBilin hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val u v).re -
           (star (modelAMat hl (D := D) hJ nCell m χ.toSub.val u v) *
            modelAMat hl (D := D) hJ nCell m ξ.toSub.val u v).re) -
        (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) *
          ((modelGammaBilin hl (D := D) hJ nBar m χ.toSub.val ξ.toSub.val u v).re -
           (star (modelAMat hl (D := D) hJ nBar m χ.toSub.val u v) *
            modelAMat hl (D := D) hJ nBar m ξ.toSub.val u v).re)) := by
    unfold modelDerivForm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hrew2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hdress : ∀ (η : HsHead s h) (a b c d : Fin J₀ × Fin J),
      ‖cellDressedTensor hl hJ η.toSub.val a b c d‖ ≤ C_dress * ((h : ℝ) + 1) ^ 8 * ‖η‖ := fun η a b c d => by
    rw [hCdress_def]; exact norm_cellDressedTensor_le hl hJ η.toSub.val a b c d
  have huv : ∀ u v : Fin J₀ × Fin J,
      |(nCell u / (D : ℝ) * (nCell v / (D : ℝ))) *
        ((modelGammaBilin hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val u v).re -
         (star (modelAMat hl (D := D) hJ nCell m χ.toSub.val u v) *
          modelAMat hl (D := D) hJ nCell m ξ.toSub.val u v).re) -
      (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) *
        ((modelGammaBilin hl (D := D) hJ nBar m χ.toSub.val ξ.toSub.val u v).re -
         (star (modelAMat hl (D := D) hJ nBar m χ.toSub.val u v) *
          modelAMat hl (D := D) hJ nBar m ξ.toSub.val u v).re)| ≤
      (16 * C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) +
        64 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 * 12) *
        (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖ := fun u v => by
    by_cases huv_ne : u ≠ v
    · have hpc_u : 0 < nCell u / (D : ℝ) := div_pos (lt_of_lt_of_le hnStar_pos (hsize u)) hDpos
      have hpc_v : 0 < nCell v / (D : ℝ) := div_pos (lt_of_lt_of_le hnStar_pos (hsize v)) hDpos
      have hpb_u : 0 < nBar u / (D : ℝ) := div_pos (lt_of_lt_of_le hnStar_pos (hnBar_ge u)) hDpos
      have hpb_v : 0 < nBar v / (D : ℝ) := div_pos (lt_of_lt_of_le hnStar_pos (hnBar_ge v)) hDpos
      have hG_can : ∀ (nTbl : Fin J₀ × Fin J → ℝ) (hu : 0 < nTbl u / (D : ℝ)) (hv : 0 < nTbl v / (D : ℝ)),
          (nTbl u / (D : ℝ) * (nTbl v / (D : ℝ))) *
            (modelGammaBilin hl (D := D) hJ nTbl m χ.toSub.val ξ.toSub.val u v).re =
          16 * (∑ a, ∑ b, ∑ b', ∑ a', star (cellDressedTensor hl hJ χ.toSub.val u a' b' v) *
            cellDressedTensor hl hJ ξ.toSub.val u a b v *
            geodesicWordMean (D / J₀) nTbl m [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a']).re := fun nTbl hu hv => by
        unfold modelGammaBilin; rw [if_pos ⟨huv_ne, hu, hv⟩]
        have h1 : (16 : ℂ) * (((nTbl u / (D : ℝ) * (nTbl v / (D : ℝ)) : ℝ) : ℂ))⁻¹ *
            (∑ a, ∑ b, ∑ b', ∑ a', star (cellDressedTensor hl hJ χ.toSub.val u a' b' v) *
              cellDressedTensor hl hJ ξ.toSub.val u a b v *
              geodesicWordMean (D / J₀) nTbl m [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a']) =
          (((16 * (nTbl u / (D : ℝ) * (nTbl v / (D : ℝ)))⁻¹ : ℝ) : ℂ)) *
            (∑ a, ∑ b, ∑ b', ∑ a', star (cellDressedTensor hl hJ χ.toSub.val u a' b' v) *
              cellDressedTensor hl hJ ξ.toSub.val u a b v *
              geodesicWordMean (D / J₀) nTbl m [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a']) := by
          push_cast; ring
        rw [h1, Complex.re_ofReal_mul]
        let pv : ℝ := nTbl u / (D : ℝ) * (nTbl v / (D : ℝ))
        have hpne : pv ≠ 0 := (mul_pos hu hv).ne'
        let SG : ℝ := (∑ a, ∑ b, ∑ b', ∑ a', star (cellDressedTensor hl hJ χ.toSub.val u a' b' v) *
          cellDressedTensor hl hJ ξ.toSub.val u a b v *
          geodesicWordMean (D / J₀) nTbl m [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a']).re
        change pv * (16 * pv⁻¹ * SG) = 16 * SG
        calc pv * (16 * pv⁻¹ * SG) = 16 * (pv * pv⁻¹) * SG := by ring
          _ = 16 * SG := by rw [mul_inv_cancel₀ hpne, mul_one]
      have hG_diff : |(nCell u / (D : ℝ) * (nCell v / (D : ℝ))) *
            (modelGammaBilin hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val u v).re -
          (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) *
            (modelGammaBilin hl (D := D) hJ nBar m χ.toSub.val ξ.toSub.val u v).re| ≤
          16 * C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) *
            (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖ := by
        rw [hG_can nCell hpc_u hpc_v, hG_can nBar hpb_u hpb_v, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
          ← Complex.sub_re]
        have hnorm_G : ‖(∑ a, ∑ b, ∑ b', ∑ a', star (cellDressedTensor hl hJ χ.toSub.val u a' b' v) *
              cellDressedTensor hl hJ ξ.toSub.val u a b v *
              geodesicWordMean (D / J₀) nCell m [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a']) -
            (∑ a, ∑ b, ∑ b', ∑ a', star (cellDressedTensor hl hJ χ.toSub.val u a' b' v) *
              cellDressedTensor hl hJ ξ.toSub.val u a b v *
              geodesicWordMean (D / J₀) nBar m [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a'])‖ ≤
            C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) *
              (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * εOcc) * ‖χ‖ * ‖ξ‖ := by
          simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
          refine (norm_sum_le _ _).trans ?_
          have hpt_G : ∀ a b b' a' : Fin J₀ × Fin J,
              ‖star (cellDressedTensor hl hJ χ.toSub.val u a' b' v) *
                cellDressedTensor hl hJ ξ.toSub.val u a b v *
                (geodesicWordMean (D / J₀) nCell m [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a'] -
                 geodesicWordMean (D / J₀) nBar m [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a'])‖ ≤
              (C_dress * ((h : ℝ) + 1) ^ 8 * ‖χ‖) * (C_dress * ((h : ℝ) + 1) ^ 8 * ‖ξ‖) *
                ((Fintype.card (RootedCactus 6) : ℝ) * (6 * M_cum ^ 6 * εOcc)) := fun a b b' a' => by
            rw [norm_mul, norm_mul, norm_star]
            have hwl : [.joint u, .joint a, .joint b, .joint v, .joint b', .joint a'] =
                List.ofFn fun r : Fin 6 => WordFactor.joint (![u, a, b, v, b', a'] r) := by simp [List.ofFn_succ]
            rw [hwl]
            have hgd := geodesicWordMean_sub_nBar_le hJ₀ hD_eq hMcum1 hocc_nn
              hnCell_nn hnCell_le1 hnBar_nn hnBar_le1 hp_diff hm_cyc hm_bd ![u, a, b, v, b', a']
            have hgd' : ‖geodesicWordMean (D / J₀) nCell m
                  (List.ofFn fun r : Fin 6 => WordFactor.joint (![u, a, b, v, b', a'] r)) -
                geodesicWordMean (D / J₀) nBar m
                  (List.ofFn fun r : Fin 6 => WordFactor.joint (![u, a, b, v, b', a'] r))‖ ≤
                (Fintype.card (RootedCactus 6) : ℝ) * (6 * M_cum ^ 6 * εOcc) :=
              hgd.trans_eq (by push_cast; ring)
            exact mul_le_mul (mul_le_mul (hdress χ u a' b' v) (hdress ξ u a b v) (norm_nonneg _) (by positivity))
              hgd' (norm_nonneg _) (by positivity)
          refine (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ => hpt_G a b b' a')))).trans_eq ?_
          simp; ring
        calc 16 * |_|
            ≤ 16 * (C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) *
                (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * εOcc) * ‖χ‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hnorm_G) (by norm_num)
          _ = 16 * C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) *
                (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * εOcc) * ‖χ‖ * ‖ξ‖ := by ring
          _ ≤ _ := by gcongr
      let S_A (nTbl : Fin J₀ × Fin J → ℝ) (η : HsHead s h) : ℂ :=
        ∑ a, ∑ b, cellDressedTensor hl hJ η.toSub.val u a b v *
          geodesicWordMean (D / J₀) nTbl m [.joint u, .joint a, .joint b, .joint v]
      have hA_can : ∀ (nTbl : Fin J₀ × Fin J → ℝ) (hu : 0 < nTbl u / (D : ℝ)) (hv : 0 < nTbl v / (D : ℝ)),
          (nTbl u / (D : ℝ) * (nTbl v / (D : ℝ))) *
            (star (modelAMat hl (D := D) hJ nTbl m χ.toSub.val u v) *
              modelAMat hl (D := D) hJ nTbl m ξ.toSub.val u v).re =
          16 * (nTbl u / (D : ℝ) * (nTbl v / (D : ℝ)))⁻¹ * (star (S_A nTbl χ) * S_A nTbl ξ).re := fun nTbl hu hv => by
        unfold modelAMat; rw [if_pos ⟨huv_ne, hu, hv⟩, if_pos ⟨huv_ne, hu, hv⟩]
        have h1 : star (4 * (((nTbl u / (D : ℝ) * (nTbl v / (D : ℝ)) : ℝ) : ℂ))⁻¹ * S_A nTbl χ) *
            (4 * (((nTbl u / (D : ℝ) * (nTbl v / (D : ℝ)) : ℝ) : ℂ))⁻¹ * S_A nTbl ξ) =
            (((16 * ((nTbl u / (D : ℝ) * (nTbl v / (D : ℝ))) ^ 2)⁻¹ : ℝ) : ℂ)) * (star (S_A nTbl χ) * S_A nTbl ξ) := by
          simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, map_ofNat]
          push_cast; ring
        change _ = _; rw [h1, Complex.re_ofReal_mul]
        let pv : ℝ := nTbl u / (D : ℝ) * (nTbl v / (D : ℝ))
        have hpne : pv ≠ 0 := (mul_pos hu hv).ne'
        let SA : ℝ := (star (S_A nTbl χ) * S_A nTbl ξ).re
        change pv * (16 * (pv ^ 2)⁻¹ * SA) = 16 * pv⁻¹ * SA
        calc pv * (16 * (pv ^ 2)⁻¹ * SA) = 16 * (pv * pv⁻¹) * pv⁻¹ * SA := by rw [sq, mul_inv]; ring
          _ = 16 * pv⁻¹ * SA := by rw [mul_inv_cancel₀ hpne, mul_one]
      have hS_bd : ∀ (nTbl : Fin J₀ × Fin J → ℝ) (hnn : ∀ z, 0 ≤ nTbl z / (D : ℝ))
          (hle : ∀ z, nTbl z / (D : ℝ) ≤ 1) (η : HsHead s h),
          ‖S_A nTbl η‖ ≤ C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 *
            ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * ‖η‖ := fun nTbl hnn hle η => by
        dsimp only [S_A]; refine (norm_sum_le _ _).trans ?_
        have hpt_S : ∀ a b : Fin J₀ × Fin J,
            ‖cellDressedTensor hl hJ η.toSub.val u a b v *
              geodesicWordMean (D / J₀) nTbl m [.joint u, .joint a, .joint b, .joint v]‖ ≤
            C_dress * ((h : ℝ) + 1) ^ 8 * ‖η‖ * ((Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4) := fun a b => by
          rw [norm_mul]
          have hwl : [.joint u, .joint a, .joint b, .joint v] =
              List.ofFn fun r : Fin 4 => WordFactor.joint (![u, a, b, v] r) := by simp [List.ofFn_succ]
          rw [hwl]
          exact mul_le_mul (hdress η u a b v) (hgeod_bd (by omega) nTbl hnn hle ![u, a, b, v]) (norm_nonneg _) (by positivity)
        refine (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hpt_S a b)).trans_eq ?_
        simp; ring
      have hS_diff : ∀ η : HsHead s h,
          ‖S_A nCell η - S_A nBar η‖ ≤ 4 * C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 *
            ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * εOcc * ‖η‖ := fun η => by
        dsimp only [S_A]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
        refine (norm_sum_le _ _).trans ?_
        have hpt_Sd : ∀ a b : Fin J₀ × Fin J,
            ‖cellDressedTensor hl hJ η.toSub.val u a b v *
              (geodesicWordMean (D / J₀) nCell m [.joint u, .joint a, .joint b, .joint v] -
               geodesicWordMean (D / J₀) nBar m [.joint u, .joint a, .joint b, .joint v])‖ ≤
            C_dress * ((h : ℝ) + 1) ^ 8 * ‖η‖ * ((Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * εOcc)) := fun a b => by
          rw [norm_mul]
          have hwl : [.joint u, .joint a, .joint b, .joint v] =
              List.ofFn fun r : Fin 4 => WordFactor.joint (![u, a, b, v] r) := by simp [List.ofFn_succ]
          rw [hwl]
          have hgd := geodesicWordMean_sub_nBar_le (k := 3) hJ₀ hD_eq hMcum1 hocc_nn
            hnCell_nn hnCell_le1 hnBar_nn hnBar_le1 hp_diff hm_cyc (fun r hr => hm_bd r (by omega)) ![u, a, b, v]
          have hgd' : ‖geodesicWordMean (D / J₀) nCell m (List.ofFn fun r : Fin 4 => WordFactor.joint (![u, a, b, v] r)) -
              geodesicWordMean (D / J₀) nBar m (List.ofFn fun r : Fin 4 => WordFactor.joint (![u, a, b, v] r))‖ ≤
              (Fintype.card (RootedCactus 4) : ℝ) * (4 * M_cum ^ 4 * εOcc) :=
            hgd.trans_eq (by push_cast; ring)
          exact mul_le_mul (hdress η u a b v) hgd' (norm_nonneg _) (by positivity)
        refine (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hpt_Sd a b)).trans_eq ?_
        simp; ring
      have hinv_diff : |(nCell u / (D : ℝ) * (nCell v / (D : ℝ)))⁻¹ -
          (nBar u / (D : ℝ) * (nBar v / (D : ℝ)))⁻¹| ≤
          4 * (D : ℝ) ^ (6 / 64 : ℝ) * εOcc := by
        have hu_lo : nStar / (D : ℝ) ≤ nCell u / (D : ℝ) := div_le_div_of_nonneg_right (hsize u) hDpos.le
        have hv_lo : nStar / (D : ℝ) ≤ nCell v / (D : ℝ) := div_le_div_of_nonneg_right (hsize v) hDpos.le
        have hrel : |nCell u / (D : ℝ) * (nCell v / (D : ℝ)) - nBar u / (D : ℝ) * (nBar v / (D : ℝ))| ≤
            2 * εOcc * (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) +
            εOcc * (nCell u / (D : ℝ) * (nBar v / (D : ℝ))) := by
          have hu_r : |nCell u / (D : ℝ) - nBar u / (D : ℝ)| ≤ εOcc * (nBar u / (D : ℝ)) := by
            rw [← sub_div, abs_div, abs_of_pos hDpos, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right (hocc u) hDpos.le
          have hv_r : |nCell v / (D : ℝ) - nBar v / (D : ℝ)| ≤ εOcc * (nBar v / (D : ℝ)) := by
            rw [← sub_div, abs_div, abs_of_pos hDpos, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right (hocc v) hDpos.le
          have hsp : nCell u / (D : ℝ) * (nCell v / (D : ℝ)) - nBar u / (D : ℝ) * (nBar v / (D : ℝ)) =
              (nCell u / (D : ℝ) - nBar u / (D : ℝ)) * (nBar v / (D : ℝ)) +
              (nCell u / (D : ℝ)) * (nCell v / (D : ℝ) - nBar v / (D : ℝ)) := by ring
          rw [hsp]; refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hpb_v, abs_of_pos hpc_u]
          have h1 := mul_le_mul_of_nonneg_right hu_r hpb_v.le
          have h2 := mul_le_mul_of_nonneg_left hv_r hpc_u.le
          have hnn : 0 ≤ εOcc * (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) := by positivity
          linarith only [h1, h2, hnn]
        let p1 : ℝ := nCell u / (D : ℝ) * (nCell v / (D : ℝ))
        let p2 : ℝ := nBar u / (D : ℝ) * (nBar v / (D : ℝ))
        have hp1 : 0 < p1 := mul_pos hpc_u hpc_v
        have hp2 : 0 < p2 := mul_pos hpb_u hpb_v
        have hinv_eq : p1⁻¹ - p2⁻¹ = (p2 - p1) / (p1 * p2) := by
          rw [div_eq_mul_inv, mul_inv p1 p2, sub_mul]
          calc p1⁻¹ - p2⁻¹
              = (p2 * p2⁻¹) * p1⁻¹ - (p1 * p1⁻¹) * p2⁻¹ := by
                rw [mul_inv_cancel₀ hp2.ne', mul_inv_cancel₀ hp1.ne', one_mul, one_mul]
            _ = p2 * (p1⁻¹ * p2⁻¹) - p1 * (p1⁻¹ * p2⁻¹) := by ring
        change |p1⁻¹ - p2⁻¹| ≤ _
        rw [hinv_eq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hp1 hp2)]
        have hinv_c : p1⁻¹ ≤ (D : ℝ) ^ (6 / 64 : ℝ) := hinv_of_ge hu_lo hv_lo
        have huc : nCell u / (D : ℝ) ≤ 2 * (nBar u / (D : ℝ)) := by
          have h1 : nCell u - nBar u ≤ εOcc * nBar u := (abs_le.mp (hocc u)).2
          have hbn : 0 ≤ nBar u := le_trans hnStar_pos.le (hnBar_ge u)
          have hmul : εOcc * nBar u ≤ nBar u := by simpa [one_mul] using mul_le_mul_of_nonneg_right hocc_le1 hbn
          have h2 : nCell u ≤ 2 * nBar u := by linarith only [h1, hmul]
          exact (div_le_div_of_nonneg_right h2 hDpos.le).trans_eq (by ring)
        have hnum : |p1 - p2| ≤ 4 * εOcc * p2 := by
          have h1 : εOcc * (nCell u / (D : ℝ) * (nBar v / (D : ℝ))) ≤ 2 * εOcc * p2 := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huc hpb_v.le) hocc_nn
            dsimp only [p2]; linarith only [this]
          dsimp only [p1, p2] at hrel ⊢; linarith only [hrel, h1]
        calc |p1 - p2| / (p1 * p2)
            ≤ (4 * εOcc * p2) / (p1 * p2) := div_le_div_of_nonneg_right hnum (mul_pos hp1 hp2).le
          _ = 4 * p1⁻¹ * εOcc := by rw [mul_div_mul_right _ _ hp2.ne', div_eq_mul_inv]; ring
          _ ≤ 4 * (D : ℝ) ^ (6 / 64 : ℝ) * εOcc := by gcongr
      have hinv_b : (nBar u / (D : ℝ) * (nBar v / (D : ℝ)))⁻¹ ≤ (D : ℝ) ^ (6 / 64 : ℝ) :=
        hinv_of_ge (div_le_div_of_nonneg_right (hnBar_ge u) hDpos.le) (div_le_div_of_nonneg_right (hnBar_ge v) hDpos.le)
      have hAA_diff : |(nCell u / (D : ℝ) * (nCell v / (D : ℝ))) *
            (star (modelAMat hl (D := D) hJ nCell m χ.toSub.val u v) *
              modelAMat hl (D := D) hJ nCell m ξ.toSub.val u v).re -
          (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) *
            (star (modelAMat hl (D := D) hJ nBar m χ.toSub.val u v) *
              modelAMat hl (D := D) hJ nBar m ξ.toSub.val u v).re| ≤
          64 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 * 12 *
            (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖ := by
        rw [hA_can nCell hpc_u hpc_v, hA_can nBar hpb_u hpb_v]
        have hsp : 16 * (nCell u / (D : ℝ) * (nCell v / (D : ℝ)))⁻¹ * (star (S_A nCell χ) * S_A nCell ξ).re -
            16 * (nBar u / (D : ℝ) * (nBar v / (D : ℝ)))⁻¹ * (star (S_A nBar χ) * S_A nBar ξ).re =
            16 * ((nCell u / (D : ℝ) * (nCell v / (D : ℝ)))⁻¹ - (nBar u / (D : ℝ) * (nBar v / (D : ℝ)))⁻¹) *
              (star (S_A nCell χ) * S_A nCell ξ).re +
            16 * (nBar u / (D : ℝ) * (nBar v / (D : ℝ)))⁻¹ *
              (star (S_A nCell χ - S_A nBar χ) * S_A nCell ξ + star (S_A nBar χ) * (S_A nCell ξ - S_A nBar ξ)).re := by
          rw [Complex.add_re, star_sub]; simp only [sub_mul, mul_sub, Complex.sub_re]; ring
        rw [hsp]
        let M_S := C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2
        have hMS_nn : 0 ≤ M_S := by dsimp only [M_S]; positivity
        have hP1 : |16 * ((nCell u / (D : ℝ) * (nCell v / (D : ℝ)))⁻¹ - (nBar u / (D : ℝ) * (nBar v / (D : ℝ)))⁻¹) *
              (star (S_A nCell χ) * S_A nCell ξ).re| ≤
            64 * M_S ^ 2 * (D : ℝ) ^ (-(1 / 64 : ℝ)) * ‖χ‖ * ‖ξ‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
          have h2 : |(star (S_A nCell χ) * S_A nCell ξ).re| ≤ (M_S * ‖χ‖) * (M_S * ‖ξ‖) :=
            (Complex.abs_re_le_norm _).trans (by
              rw [norm_mul, norm_star]
              exact mul_le_mul (hS_bd nCell hnCell_nn hnCell_le1 χ) (hS_bd nCell hnCell_nn hnCell_le1 ξ)
                (norm_nonneg _) (mul_nonneg hMS_nn (norm_nonneg _)))
          calc _ ≤ 16 * (4 * (D : ℝ) ^ (6 / 64 : ℝ) * εOcc) * ((M_S * ‖χ‖) * (M_S * ‖ξ‖)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv_diff (by norm_num)) h2 (abs_nonneg _) (by positivity)
            _ = 64 * M_S ^ 2 * ((D : ℝ) ^ (6 / 64 : ℝ) * εOcc) * ‖χ‖ * ‖ξ‖ := by ring
            _ ≤ _ := by gcongr
        have hP2 : |16 * (nBar u / (D : ℝ) * (nBar v / (D : ℝ)))⁻¹ *
              (star (S_A nCell χ - S_A nBar χ) * S_A nCell ξ + star (S_A nBar χ) * (S_A nCell ξ - S_A nBar ξ)).re| ≤
            128 * M_S ^ 2 * (D : ℝ) ^ (-(1 / 64 : ℝ)) * ‖χ‖ * ‖ξ‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos (inv_pos.mpr (mul_pos hpb_u hpb_v))]
          have h2 : |(star (S_A nCell χ - S_A nBar χ) * S_A nCell ξ + star (S_A nBar χ) * (S_A nCell ξ - S_A nBar ξ)).re| ≤
              8 * M_S ^ 2 * εOcc * ‖χ‖ * ‖ξ‖ := by
            refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
            rw [norm_mul, norm_star, norm_mul, norm_star]
            have ha := mul_le_mul (hS_diff χ) (hS_bd nCell hnCell_nn hnCell_le1 ξ) (norm_nonneg _) (by positivity)
            have hb := mul_le_mul (hS_bd nBar hnBar_nn hnBar_le1 χ) (hS_diff ξ) (norm_nonneg _) (by positivity)
            dsimp only [M_S] at *; linarith
          calc _ ≤ 16 * (D : ℝ) ^ (6 / 64 : ℝ) * (8 * M_S ^ 2 * εOcc * ‖χ‖ * ‖ξ‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv_b (by norm_num)) h2 (abs_nonneg _) (by positivity)
            _ = 128 * M_S ^ 2 * ((D : ℝ) ^ (6 / 64 : ℝ) * εOcc) * ‖χ‖ * ‖ξ‖ := by ring
            _ ≤ _ := by gcongr
        refine (abs_add_le _ _).trans ((add_le_add hP1 hP2).trans ?_)
        have hM_sq : M_S ^ 2 = C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 *
            ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 := by dsimp only [M_S]; ring
        rw [hM_sq]
        have hnn : 0 ≤ C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 *
            ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D : ℝ) ^ (-(1 / 64 : ℝ)) * ‖χ‖ * ‖ξ‖ := by positivity
        linarith
      have hsp_tot : (nCell u / (D : ℝ) * (nCell v / (D : ℝ))) *
          ((modelGammaBilin hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val u v).re -
           (star (modelAMat hl (D := D) hJ nCell m χ.toSub.val u v) *
            modelAMat hl (D := D) hJ nCell m ξ.toSub.val u v).re) -
        (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) *
          ((modelGammaBilin hl (D := D) hJ nBar m χ.toSub.val ξ.toSub.val u v).re -
           (star (modelAMat hl (D := D) hJ nBar m χ.toSub.val u v) *
            modelAMat hl (D := D) hJ nBar m ξ.toSub.val u v).re) =
        ((nCell u / (D : ℝ) * (nCell v / (D : ℝ))) * (modelGammaBilin hl (D := D) hJ nCell m χ.toSub.val ξ.toSub.val u v).re -
         (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) * (modelGammaBilin hl (D := D) hJ nBar m χ.toSub.val ξ.toSub.val u v).re) -
        ((nCell u / (D : ℝ) * (nCell v / (D : ℝ))) * (star (modelAMat hl (D := D) hJ nCell m χ.toSub.val u v) *
            modelAMat hl (D := D) hJ nCell m ξ.toSub.val u v).re -
         (nBar u / (D : ℝ) * (nBar v / (D : ℝ))) * (star (modelAMat hl (D := D) hJ nBar m χ.toSub.val u v) *
            modelAMat hl (D := D) hJ nBar m ξ.toSub.val u v).re) := by ring
      rw [hsp_tot]; exact (abs_sub _ _).trans (by linarith)
    · unfold modelGammaBilin modelAMat
      simp [huv_ne]; positivity
  refine (Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => huv u v)).trans ?_
  calc ∑ _u : Fin J₀ × Fin J, ∑ _v : Fin J₀ × Fin J,
          ((16 * C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) +
            64 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 * 12) *
            (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖)
      = (16 * C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) +
            64 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 * 12) *
          (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 6 * (D : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖ := by
        simp; ring
    _ ≤ (16 * C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) +
            64 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 * 12) *
          (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖ := by
        have hKp : ((J₀ : ℝ) * (J : ℝ)) ^ 6 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ P_K := pow_le_pow_right₀ hK_ge1 hPK
        gcongr

set_option maxHeartbeats 2500000 in
/-- **First-Derivative Cell-Map Convergence (`DF_D^cell(0) → T_{h,θ}` in `HsOp s (hSeq i)`):**
combines `sampleFourCycleDeriv1_zero_inner_eq`, `measA_and_measGamma_calib_diff_le`,
`meas_raw_sub_model_schur_le`, `measGamma_polarization` + `modelGammaBilin_polarization_symm`,
`modelGammaBilin_symm_diff_le`, `geodesicWordMean_sub_nBar_le`, and `modelDerivHsOp_eff_sub_cyclicTOpHs_tendsto_zero`. -/
theorem cellDerivZero_sub_native_tendsto_zero {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (published : MeckesMeckesCor17) (L : ComplexLaboratory lam)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun i =>
      ‖physMeanMapDeriv1 (c := c) hl L s hSeq (effAStar hl hs) (effGStar hl hs) i 0 -
        cyclicTOpHs hl s (hSeq i) (effTheta hl c L i)‖) atTop (𝓝 0) := by
  let A_star := effAStar hl hs
  let G_star := effGStar hl hs
  have hA : 0 < A_star := effAStar_pos hl hs
  have hG : 0 < G_star := effGStar_pos hl hs
  have hsup := fun r => eff_good_chart_conc_compl_superpoly hl hs published hc L hSeq r
  let Mbar : ℝ := selectedMbar lam
  have hMbar_ge1 : 1 ≤ Mbar := selectedMbar_ge_one lam
  have hMbar_pos : 0 < Mbar := lt_of_lt_of_le zero_lt_one hMbar_ge1
  let D : ℕ → ℕ := fun i => 2 ^ L.N i
  have hD_top : Tendsto D atTop atTop := by
    simpa [D, Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => (D i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD_top
  obtain ⟨C_B, hCB_pos, hB_bd⟩ := sampleFourCycle_uniform_bounds hl hs hMbar_pos.le hA.le hG.le
  obtain ⟨C_Z, hCZ_pos, hZ_bd⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  obtain ⟨Cw4, Pw4, hCw4_nn, hCw4⟩ := wordErrBound_le_poly Mbar hMbar_ge1 4
  obtain ⟨Cw6, Pw6, hCw6_nn, hCw6⟩ := wordErrBound_le_poly Mbar hMbar_ge1 6
  let M_cum : ℝ := 1 + ∑ r : Fin 7, ((nativeQCumulant_chebRep hl r.val).norm + 1)
  have hMcum1 : 1 ≤ M_cum := by
    dsimp only [M_cum]
    have : 0 ≤ ∑ r : Fin 7, ((nativeQCumulant_chebRep hl r.val).norm + 1) :=
      Finset.sum_nonneg fun r _ => by linarith [(nativeQCumulant_chebRep hl r.val).norm_nonneg (chebR_pos hl).le]
    linarith
  let C_dress : ℝ := (nativeGKernelUpper lam) ^ 4 * (qHermiteConst lam) ^ 4
  have hCdress_nn : 0 ≤ C_dress := by dsimp only [C_dress]; positivity
  let C_A : ℝ := C_Z * (Mbar + 1) ^ 4 + 4 * C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4
  have hCA_nn : 0 ≤ C_A := by dsimp only [C_A]; positivity
  let C_good : ℝ :=
    12 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) +
    32 * C_dress ^ 2 * (1 + Cw6) +
    16 * C_dress ^ 2 * Cw6 +
    8 * C_A * (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) +
    16 * C_dress ^ 2 * ((Fintype.card (RootedCactus 6) : ℝ) * 6 * M_cum ^ 6) +
    64 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 * 12
  have hCgood_nn : 0 ≤ C_good := by dsimp only [C_good]; positivity
  let P_h : ℕ := 8 * s + 16
  let P_K : ℕ := max 10 (6 + max Pw4 Pw6 + 4)
  let C_mod : ℝ := 16 * C_dress ^ 2 * (Fintype.card (RootedCactus 6) : ℝ) * M_cum ^ 6 +
    16 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8
  have hlim_mod := modelDerivHsOp_eff_sub_cyclicTOpHs_tendsto_zero hl hc L s hSeq hsub
  have hlim_good := (sublog_poly_mul_rpow_tendsto_zero hl hc L hSeq hsub P_h P_K 0
    (show (0 : ℝ) < 1 / 64 by norm_num)).const_mul C_good
  rw [mul_zero] at hlim_good
  have hlim_bad : Tendsto (fun i =>
      (C_B + C_mod) *
      (((hSeq i : ℝ) + 1) ^ P_h * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 6 * (D i : ℝ) ^ (6 / 64 : ℝ)) *
      (effFactoryMeasure hl c L i
        {w | ¬ (goodAdmitted (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) w.2.2 w.2.1 (effQ0 hl c L i) ∧
          chartEventE hl (effJ0_pos hl c L i) (effJ_pos hl c L i) Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
            (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w.2.2 w.2.1 ∧
          pureCellConcEvent (effJ0_pos hl c L i) (effJ_pos hl c L i) (effJ0_dvd hl c L i)
            w.2.2 (effQ0 hl c L i) ((D i : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1)}).toReal) atTop (𝓝 0) := by
    have h1 := (hsup 1).const_mul (C_B + C_mod)
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h1
    filter_upwards [eff_K_le_rpow_eventually hl hc L (show (0 : ℝ) < 1 / 24 by norm_num),
      eff_sublog_h_pow_le_rpow_eventually L hSeq hsub P_h (show (0 : ℝ) < 1 / 4 by norm_num),
      hDr_top.eventually (eventually_ge_atTop (1 : ℝ))] with i hKi hhi hD1
    have hD0 : 0 < (D i : ℝ) := by linarith
    have hK6 : ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 6 ≤ (D i : ℝ) ^ (1 / 4 : ℝ) := by
      calc _ ≤ ((D i : ℝ) ^ (1 / 24 : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) hKi 6
        _ = (D i : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul_natCast hD0.le]; norm_num
    have hprod : ((hSeq i : ℝ) + 1) ^ P_h * ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) ^ 6 * (D i : ℝ) ^ (6 / 64 : ℝ) ≤
        (D i : ℝ) ^ 1 := by
      calc _ ≤ (D i : ℝ) ^ (1 / 4 : ℝ) * (D i : ℝ) ^ (1 / 4 : ℝ) * (D i : ℝ) ^ (6 / 64 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hhi hK6 (by positivity) (by positivity)) (by positivity)
        _ = (D i : ℝ) ^ (38 / 64 : ℝ) := by rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]; norm_num
        _ ≤ (D i : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        _ = (D i : ℝ) ^ 1 := by rw [Real.rpow_one, pow_one]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod ENNReal.toReal_nonneg) (by positivity)
  have hlim_tot := (hlim_good.add hlim_bad).add hlim_mod
  simp only [add_zero] at hlim_tot
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_tot
  filter_upwards [eff_eq_selected_eventually hl hc L, selectedQ0_refAdmitted_eventually hl hc L,
    eff_cumulant_disc_le_selectedEpsilonTotal hl hc L, eff_nMin_lower_eventually hl hc L,
    (selectedEpsilonTotal_tendsto_zero hl L).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hDr_top.eventually (eventually_ge_atTop (16 : ℝ))] with i heff hsel hdisc hnMin hε1 hD16
  have hDpos : 0 < (D i : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D i : ℝ) := by linarith
  have hDnat : 0 < 2 ^ L.N i := Nat.two_pow_pos (L.N i)
  have hN1 : 1 ≤ L.N i := by
    by_contra hlt; push_neg at hlt
    have h0 : L.N i = 0 := Nat.lt_one_iff.mp hlt
    have : (D i : ℝ) = 1 := by simp [D, h0]
    linarith
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) := effFactoryMeasure_isProbability hl c L hN1
  let μ := effFactoryMeasure hl c L i
  let h := hSeq i
  let J₀ := effJ0 hl c L i
  let J := effJ hl c L i
  let hJ₀ := effJ0_pos hl c L i
  let hJ := effJ_pos hl c L i
  let hJ₀D := effJ0_dvd hl c L i
  let hJD := effJ_dvd hl c L i
  let nBar := effMeanCount hl c L i
  let Q₀ := effQ0 hl c L i
  let m := coarseMoment hJ₀D Q₀
  let modOp : HsOp s h := modelDerivHsOp hl (D := 2 ^ L.N i) hJ nBar m s h
  have htri : ‖physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 - cyclicTOpHs hl s h (effTheta hl c L i)‖ ≤
      ‖physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 - modOp‖ +
      ‖modOp - cyclicTOpHs hl s h (effTheta hl c L i)‖ := by
    have : physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 - cyclicTOpHs hl s h (effTheta hl c L i) =
        (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 - modOp) +
        (modOp - cyclicTOpHs hl s h (effTheta hl c L i)) := by abel
    rw [this]; exact norm_add_le _ _
  refine htri.trans (add_le_add ?_ le_rfl)
  have hD_eq : 2 ^ L.N i = J₀ * (2 ^ L.N i / J₀) := (Nat.mul_div_cancel' hJ₀D).symm
  have hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]) :=
    coarseMoment_cyclic hJ₀D Q₀
  have hnBar_nn : ∀ u, 0 ≤ nBar u / (D i : ℝ) := fun u => div_nonneg (interchangeMeanCount_nonneg _ _ _ u) hDpos.le
  have hnBar_le1 : ∀ u, nBar u / (D i : ℝ) ≤ 1 := fun u => by
    have hsum := interchangeMeanCount_sum hJ₀ hJ (physicalInterchangeMeasure lam (effB hl c L i) (effTau hl c L i) (2 ^ L.N i))
    have hle : nBar u ≤ (D i : ℝ) :=
      (Finset.single_le_sum (fun v _ => interchangeMeanCount_nonneg hJ₀ hJ _ v) (Finset.mem_univ u)).trans_eq hsum
    exact (div_le_one hDpos).mpr hle
  have hK_eq : (Fintype.card (Fin J₀ × Fin J) : ℝ) = (J₀ : ℝ) * (J : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hK_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) := by
    have : 1 ≤ J₀ * J := Nat.mul_pos hJ₀ hJ; exact_mod_cast this
  have h1h : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hm_bd : ∀ r : ℕ, r ≤ 6 → ∀ α : Fin r → Fin J₀, ‖normCumulantArray J₀ m r α‖ ≤ M_cum := fun r hr α => by
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
    · unfold normCumulantArray; rw [coarseCumulant]; simp; linarith
    · have h1 := hdisc r (Finset.mem_Icc.mpr ⟨hr0, hr⟩)
      have hpt_d : ‖normCumulantArray J₀ m r α - nativeCumulantCellAvg hl hJ₀ r α‖ ≤ 1 :=
        (Finset.single_le_sum (f := fun βs => ‖normCumulantArray J₀ m r βs - nativeCumulantCellAvg hl hJ₀ r βs‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ α)).trans (h1.trans hε1)
      have hnat_bd : ‖nativeCumulantCellAvg hl hJ₀ r α‖ ≤ (nativeQCumulant_chebRep hl r).norm := by
        rw [nativeCumulantCellAvg_eq_tsum_cheb hl hJ₀ hr0 α, Complex.norm_real, Real.norm_eq_abs]
        have hsum_abs : Summable (fun ns : Fin r → ℕ => |(nativeQCumulant_chebRep hl r).coeff ns|) :=
          (nativeQCumulant_chebRep hl r).summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _) fun ns =>
            le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (chebR_gt_one hl).le)
        have hle : ∀ ns : Fin r → ℕ, |(nativeQCumulant_chebRep hl r).coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (α j)| ≤
            |(nativeQCumulant_chebRep hl r).coeff ns| := fun ns => by
          rw [abs_mul, Finset.abs_prod]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => cellCheb_abs_le_one hl hJ₀ (ns j) (α j))
        calc |∑' ns, _| ≤ ∑' ns, |(nativeQCumulant_chebRep hl r).coeff ns * ∏ j : Fin r, cellCheb hl hJ₀ (ns j) (α j)| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (Summable.of_abs (hsum_abs.of_nonneg_of_le (fun _ => abs_nonneg _) hle)).norm
          _ ≤ ∑' ns, |(nativeQCumulant_chebRep hl r).coeff ns| := (hsum_abs.of_nonneg_of_le (fun _ => abs_nonneg _) hle).tsum_le_tsum hle hsum_abs
          _ ≤ (nativeQCumulant_chebRep hl r).norm := nativeQCumulant_chebRep_tsum_abs_le_norm hl r
      have htri_c := norm_le_insert' (normCumulantArray J₀ m r α) (nativeCumulantCellAvg hl hJ₀ r α)
      have hsum_ge : (nativeQCumulant_chebRep hl r).norm + 1 ≤ M_cum := by
        dsimp only [M_cum]
        have hsingle := Finset.single_le_sum (f := fun j : Fin 7 => (nativeQCumulant_chebRep hl j.val).norm + 1)
          (fun j _ => by linarith [(nativeQCumulant_chebRep hl j.val).norm_nonneg (chebR_pos hl).le])
          (Finset.mem_univ (⟨r, by omega⟩ : Fin 7))
        linarith
      linarith
  -- Helper: geodesic word norm bound for `k + 1 ≤ 6`
  have hgeod_bd : ∀ {k : ℕ} (hk : k + 1 ≤ 6) (nTbl : Fin J₀ × Fin J → ℝ)
      (hnn : ∀ u, 0 ≤ nTbl u / (D i : ℝ)) (hle : ∀ u, nTbl u / (D i : ℝ) ≤ 1)
      (xs : Fin (k + 1) → Fin J₀ × Fin J),
      ‖geodesicWordMean (2 ^ L.N i / J₀) nTbl m (List.ofFn fun r => WordFactor.joint (xs r))‖ ≤
        (Fintype.card (RootedCactus (k + 1)) : ℝ) * M_cum ^ (k + 1) := fun {k} hk nTbl hnn hle xs => by
    rw [geodesicWordMean_eq_cactus_sum hJ₀ hD_eq nTbl m hm_cyc xs]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun T _ => ?_).trans (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    rw [norm_mul]
    have hcp : ‖cumulantProd J₀ m T (fun r => (xs r).1)‖ ≤ M_cum ^ (k + 1) := by
      rw [cumulantProd_eq_listProd]; unfold cumulantListProd
      have hL : ∀ L : List (List (Fin (k + 1))), (∀ B ∈ L, B.length ≤ k + 1) →
          ‖(L.map fun B => normCumulantArray J₀ m B.length (fun r => (xs (B.get r)).1)).prod‖ ≤ M_cum ^ L.length := by
        intro L; induction L with
        | nil => intro _; simp
        | cons B tl ih =>
          intro hlen; simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
          rw [norm_mul, mul_comm (M_cum ^ tl.length)]
          exact mul_le_mul (hm_bd B.length ((hlen B List.mem_cons_self).trans hk) _)
            (ih fun B' hB' => hlen B' (List.mem_cons_of_mem _ hB')) (norm_nonneg _) (by linarith)
      exact (hL (cactusBlocks T) (cactusBlocks_length_le T)).trans (pow_le_pow_right₀ hMcum1 (cactusBlocks_length_le_n T))
    have hkw : ‖((krewerasBlocks T).map fun B => krewerasBlockWeight (fun u => nTbl u / (D i : ℝ)) xs B).prod‖ ≤ 1 := by
      have hL : ∀ L : List (Finset (Fin (k + 1))),
          ‖(L.map fun B => krewerasBlockWeight (fun u => nTbl u / (D i : ℝ)) xs B).prod‖ ≤ 1 := by
        intro L; induction L with
        | nil => simp
        | cons B tl ih =>
          simp only [List.map_cons, List.prod_cons, norm_mul]
          have hB1 : ‖krewerasBlockWeight (fun u => nTbl u / (D i : ℝ)) xs B‖ ≤ 1 := by
            by_cases hne : B.Nonempty
            · obtain ⟨i₀, hi₀⟩ := hne; rw [krewerasBlockWeight_const_eq _ xs i₀ hi₀]
              split_ifs
              · rw [Complex.norm_real, Real.norm_of_nonneg (hnn _)]; exact hle _
              · simp
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; unfold krewerasBlockWeight; simp
          exact (mul_le_mul hB1 ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact hL _
    exact (mul_le_mul hcp hkw (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  -- Split `physMeanMapDeriv1 - modOp = ∫ (sampleFourCycleDeriv1 - modOp)` and use `hsOp_norm_le_of_realInner4_le` on the good event + bad event norm!
  let nStar : ℝ := (D i : ℝ) ^ (61 / 64 : ℝ)
  have hnStar_pos : 0 < nStar := Real.rpow_pos_of_pos hDpos _
  have hD_div_nStar : (D i : ℝ) / nStar = (D i : ℝ) ^ (3 / 64 : ℝ) := by
    dsimp only [nStar]; conv_lhs => arg 1; rw [← Real.rpow_one (D i : ℝ)]
    rw [← Real.rpow_sub hDpos]; norm_num
  have hD_div_nStar_sq : ((D i : ℝ) / nStar) ^ 2 = (D i : ℝ) ^ (6 / 64 : ℝ) := by
    rw [hD_div_nStar, ← Real.rpow_mul_natCast hDpos.le]; norm_num
  have hinv_of_ge : ∀ {a b : ℝ}, nStar / (D i : ℝ) ≤ a → nStar / (D i : ℝ) ≤ b →
      (a * b)⁻¹ ≤ (D i : ℝ) ^ (6 / 64 : ℝ) := fun {a b} ha hb => by
    have hpos_lo : 0 < nStar / (D i : ℝ) := div_pos hnStar_pos hDpos
    calc (a * b)⁻¹ ≤ (nStar / (D i : ℝ) * (nStar / (D i : ℝ)))⁻¹ :=
          inv_anti₀ (mul_pos hpos_lo hpos_lo) (mul_le_mul ha hb hpos_lo.le (lt_of_lt_of_le hpos_lo ha).le)
      _ = ((D i : ℝ) / nStar) ^ 2 := by field_simp [hnStar_pos.ne', hDpos.ne']
      _ = (D i : ℝ) ^ (6 / 64 : ℝ) := hD_div_nStar_sq
  -- Bound `‖modOp‖` via `hsOp_norm_le_of_realInner4_le`
  have hmodOp_norm : ‖modOp‖ ≤ C_mod * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ 6 * (D i : ℝ) ^ (6 / 64 : ℝ)) := by
    have hbil : ∀ χ ξ : HsHead s h,
        |realInner4 χ.toSub.val (modOp ξ).toSub.val| ≤
          C_mod * (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 6 * (D i : ℝ) ^ (6 / 64 : ℝ)) * ‖χ‖ * ‖ξ‖ := fun χ ξ => by
      have heq : realInner4 χ.toSub.val (modOp ξ).toSub.val =
          modelDerivForm hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val ξ.toSub.val :=
        realInner4_modelDerivOp hl hJ nBar m h χ.toSub ξ.toSub
      rw [heq]; unfold modelDerivForm
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ u v : Fin J₀ × Fin J,
          |(nBar u / (D i : ℝ) * (nBar v / (D i : ℝ))) *
            ((modelGammaBilin hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val ξ.toSub.val u v).re -
             (star (modelAMat hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val u v) *
              modelAMat hl (D := 2 ^ L.N i) hJ nBar m ξ.toSub.val u v).re)| ≤
          C_mod * (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D i : ℝ) ^ (6 / 64 : ℝ)) * ‖χ‖ * ‖ξ‖ := fun u v => by
        have hpu : nStar / (D i : ℝ) ≤ nBar u / (D i : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hnMin.1 u]) hDpos.le
        have hpv : nStar / (D i : ℝ) ≤ nBar v / (D i : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hnMin.1 v]) hDpos.le
        have hpu_pos : 0 < nBar u / (D i : ℝ) := lt_of_lt_of_le (div_pos hnStar_pos hDpos) hpu
        have hpv_pos : 0 < nBar v / (D i : ℝ) := lt_of_lt_of_le (div_pos hnStar_pos hDpos) hpv
        have hinv_le : (nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)))⁻¹ ≤ (D i : ℝ) ^ (6 / 64 : ℝ) :=
          hinv_of_ge hpu hpv
        have hG_bd : |(nBar u / (D i : ℝ) * (nBar v / (D i : ℝ))) *
            (modelGammaBilin hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val ξ.toSub.val u v).re| ≤
            16 * C_dress ^ 2 * (Fintype.card (RootedCactus 6) : ℝ) * M_cum ^ 6 *
              (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4) * ‖χ‖ * ‖ξ‖ := by
          unfold modelGammaBilin
          by_cases hc0 : u ≠ v ∧ 0 < nBar u / (D i : ℝ) ∧ 0 < nBar v / (D i : ℝ)
          · rw [if_pos hc0]
            have hcan : (nBar u / (D i : ℝ) * (nBar v / (D i : ℝ))) *
                (16 * (((nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) : ℝ) : ℂ))⁻¹ *
                  ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
                    cellDressedTensor hl hJ ξ.toSub.val u w t v *
                    geodesicWordMean (2 ^ L.N i / J₀) nBar m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']).re =
                16 * (∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
                    cellDressedTensor hl hJ ξ.toSub.val u w t v *
                    geodesicWordMean (2 ^ L.N i / J₀) nBar m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']).re := by
              have hne : nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) ≠ 0 := (mul_pos hpu_pos hpv_pos).ne'
              have hof : (16 : ℂ) * (((nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) : ℝ) : ℂ))⁻¹ =
                  (((16 * (nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)))⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
              rw [hof, Complex.re_ofReal_mul]
              have h1 : (nBar u / (D i : ℝ) * (nBar v / (D i : ℝ))) * (16 * (nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)))⁻¹) = 16 := by
                rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
              rw [← mul_assoc, h1]
            rw [hcan, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
            have hsum6 : |((∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
                star (cellDressedTensor hl hJ χ.toSub.val u w' t' v) *
                cellDressedTensor hl hJ ξ.toSub.val u w t v *
                geodesicWordMean (2 ^ L.N i / J₀) nBar m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']).re)| ≤
                C_dress ^ 2 * (Fintype.card (RootedCactus 6) : ℝ) * M_cum ^ 6 *
                  (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4) * ‖χ‖ * ‖ξ‖ := by
              refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
              calc ∑ w : Fin J₀ × Fin J, ‖_‖
                  ≤ ∑ _w : Fin J₀ × Fin J, ∑ _t : Fin J₀ × Fin J, ∑ _t' : Fin J₀ × Fin J, ∑ _w' : Fin J₀ × Fin J,
                      ((C_dress * ((h : ℝ) + 1) ^ 8 * ‖χ‖) * (C_dress * ((h : ℝ) + 1) ^ 8 * ‖ξ‖) *
                        ((Fintype.card (RootedCactus 6) : ℝ) * M_cum ^ 6)) := by
                    refine Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
                      (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ =>
                        (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => ?_)))
                    rw [norm_mul, norm_mul, norm_star]
                    have hwl : [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] =
                        List.ofFn fun r : Fin 6 => WordFactor.joint (![u, w, t, v, t', w'] r) := by simp [List.ofFn_succ]
                    rw [hwl]
                    exact mul_le_mul (mul_le_mul (norm_cellDressedTensor_le hl hJ χ.toSub.val u w' t' v)
                      (norm_cellDressedTensor_le hl hJ ξ.toSub.val u w t v) (norm_nonneg _) (by positivity))
                      (hgeod_bd (by omega) nBar hnBar_nn hnBar_le1 ![u, w, t, v, t', w']) (norm_nonneg _) (by positivity)
                _ = C_dress ^ 2 * (Fintype.card (RootedCactus 6) : ℝ) * M_cum ^ 6 *
                      (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4) * ‖χ‖ * ‖ξ‖ := by simp; ring
            exact (mul_le_mul_of_nonneg_left hsum6 (by norm_num)).trans_eq (by ring)
          · rw [if_neg hc0]; simp; positivity
        have hA_bd : ∀ η : HsHead s h,
            ‖((nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) : ℝ) : ℂ) * modelAMat hl (D := 2 ^ L.N i) hJ nBar m η.toSub.val u v‖ ≤
              4 * C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 *
                (((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2) * ‖η‖ := fun η => by
          unfold modelAMat
          by_cases hc0 : u ≠ v ∧ 0 < nBar u / (D i : ℝ) ∧ 0 < nBar v / (D i : ℝ)
          · rw [if_pos hc0]
            have hcan : ((nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) : ℝ) : ℂ) *
                (4 * (((nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) : ℝ) : ℂ))⁻¹ *
                  ∑ w, ∑ t', cellDressedTensor hl hJ η.toSub.val u w t' v *
                    geodesicWordMean (2 ^ L.N i / J₀) nBar m [.joint u, .joint w, .joint t', .joint v]) =
                4 * ∑ w, ∑ t', cellDressedTensor hl hJ η.toSub.val u w t' v *
                    geodesicWordMean (2 ^ L.N i / J₀) nBar m [.joint u, .joint w, .joint t', .joint v] := by
              have hne : ((nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (mul_pos hpu_pos hpv_pos).ne'
              calc _ = (((nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) : ℝ) : ℂ) *
                      (((nBar u / (D i : ℝ) * (nBar v / (D i : ℝ)) : ℝ) : ℂ))⁻¹) *
                      (4 * ∑ w, ∑ t', cellDressedTensor hl hJ η.toSub.val u w t' v *
                        geodesicWordMean (2 ^ L.N i / J₀) nBar m [.joint u, .joint w, .joint t', .joint v]) := by ring
                _ = _ := by rw [mul_inv_cancel₀ hne, one_mul]
            rw [hcan, norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
            have hsum4 : ‖∑ w : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, cellDressedTensor hl hJ η.toSub.val u w t' v *
                geodesicWordMean (2 ^ L.N i / J₀) nBar m [.joint u, .joint w, .joint t', .joint v]‖ ≤
                C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 *
                  (((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2) * ‖η‖ := by
              refine (norm_sum_le _ _).trans ?_
              calc ∑ w : Fin J₀ × Fin J, ‖_‖
                  ≤ ∑ _w : Fin J₀ × Fin J, ∑ _t' : Fin J₀ × Fin J,
                      ((C_dress * ((h : ℝ) + 1) ^ 8 * ‖η‖) * ((Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4)) := by
                    refine Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
                    rw [norm_mul]
                    have hwl : [.joint u, .joint w, .joint t', .joint v] =
                        List.ofFn fun r : Fin 4 => WordFactor.joint (![u, w, t', v] r) := by simp [List.ofFn_succ]
                    rw [hwl]
                    exact mul_le_mul (norm_cellDressedTensor_le hl hJ η.toSub.val u w t' v)
                      (hgeod_bd (by omega) nBar hnBar_nn hnBar_le1 ![u, w, t', v]) (norm_nonneg _) (by positivity)
                _ = C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 *
                      (((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2) * ‖η‖ := by simp; ring
            exact (mul_le_mul_of_nonneg_left hsum4 (by norm_num)).trans_eq (by ring)
          · rw [if_neg hc0]; simp; positivity
        have hAA_bd : |(nBar u / (D i : ℝ) * (nBar v / (D i : ℝ))) *
            (star (modelAMat hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val u v) *
              modelAMat hl (D := 2 ^ L.N i) hJ nBar m ξ.toSub.val u v).re| ≤
            16 * C_dress ^ 2 * (Fintype.card (RootedCactus 4) : ℝ) ^ 2 * M_cum ^ 8 *
              (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D i : ℝ) ^ (6 / 64 : ℝ)) * ‖χ‖ * ‖ξ‖ := by
          let puv : ℝ := nBar u / (D i : ℝ) * (nBar v / (D i : ℝ))
          have hpuv_pos : 0 < puv := mul_pos hpu_pos hpv_pos
          have hrew : puv * (star (modelAMat hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val u v) *
                modelAMat hl (D := 2 ^ L.N i) hJ nBar m ξ.toSub.val u v).re =
              puv⁻¹ * (star ((puv : ℂ) * modelAMat hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val u v) *
                ((puv : ℂ) * modelAMat hl (D := 2 ^ L.N i) hJ nBar m ξ.toSub.val u v)).re := by
            have hmul : star ((puv : ℂ) * modelAMat hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val u v) *
                ((puv : ℂ) * modelAMat hl (D := 2 ^ L.N i) hJ nBar m ξ.toSub.val u v) =
                (((puv ^ 2 : ℝ) : ℂ)) * (star (modelAMat hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val u v) *
                  modelAMat hl (D := 2 ^ L.N i) hJ nBar m ξ.toSub.val u v) := by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; push_cast; ring
            rw [hmul, Complex.re_ofReal_mul]
            have hne : puv ≠ 0 := hpuv_pos.ne'
            field_simp [hne]
          change |puv * _| ≤ _
          rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hpuv_pos)]
          have hre_bd : |(star ((puv : ℂ) * modelAMat hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val u v) *
              ((puv : ℂ) * modelAMat hl (D := 2 ^ L.N i) hJ nBar m ξ.toSub.val u v)).re| ≤
              (4 * C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 * (((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2) * ‖χ‖) *
              (4 * C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 * (((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2) * ‖ξ‖) := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_star]
            exact mul_le_mul (hA_bd χ) (hA_bd ξ) (norm_nonneg _) (by positivity)
          exact (mul_le_mul hinv_le hre_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hD6 : (1 : ℝ) ≤ (D i : ℝ) ^ (6 / 64 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
        have hG_bd' : |(nBar u / (D i : ℝ) * (nBar v / (D i : ℝ))) *
            (modelGammaBilin hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val ξ.toSub.val u v).re| ≤
            16 * C_dress ^ 2 * (Fintype.card (RootedCactus 6) : ℝ) * M_cum ^ 6 *
              (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D i : ℝ) ^ (6 / 64 : ℝ)) * ‖χ‖ * ‖ξ‖ :=
          hG_bd.trans (by
            have h1 := mul_le_mul_of_nonneg_left hD6 (by positivity : 0 ≤ 16 * C_dress ^ 2 * (Fintype.card (RootedCactus 6) : ℝ) * M_cum ^ 6 * (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4) * ‖χ‖ * ‖ξ‖)
            linarith)
        rw [mul_sub]; exact (abs_sub _ _).trans (by dsimp only [C_mod]; linarith)
      calc ∑ u : Fin J₀ × Fin J, |∑ v : Fin J₀ × Fin J, _|
          ≤ ∑ _u : Fin J₀ × Fin J, ∑ _v : Fin J₀ × Fin J,
              (C_mod * (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D i : ℝ) ^ (6 / 64 : ℝ)) * ‖χ‖ * ‖ξ‖) :=
            Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => hterm u v)
        _ = _ := by simp; ring
    refine (hsOp_norm_le_of_realInner4_le modOp (by positivity) hbil).trans_eq ?_
    dsimp only [P_h]; rw [pow_add]; ring
  -- Integral split of `physMeanMapDeriv1 ... 0 - modOp`
  let G : Set (FactorySpace (2 ^ L.N i) J₀) :=
    {w | goodAdmitted hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w.2.2 w.2.1 ∧
      pureCellConcEvent hJ₀ hJ hJ₀D w.2.2 Q₀ ((D i : ℝ) ^ (-(3 / 8 : ℝ))) w.2.1}
  let Fop : FactorySpace (2 ^ L.N i) J₀ → HsOp s h := fun w =>
    sampleFourCycleDeriv1 hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 - modOp
  have hint_s1 : Integrable (fun w => sampleFourCycleDeriv1 hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ s h A_star G_star w 0) μ :=
    Integrable.of_bound (sampleFourCycleDeriv1_measurable hl hN1 hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ s h A_star G_star 0).aestronglyMeasurable
      (C_B * ((h : ℝ) + 1) ^ (4 * s + 8))
      (Eventually.of_forall fun w => (hB_bd hN1 hJ₀ hJ (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ h w (ξ := 0) (by simp [(chartFixedRadius_pos A_star G_star).le])).2.1)
  have hint_F : Integrable Fop μ := hint_s1.sub (integrable_const modOp)
  have hsub_int : physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i 0 - modOp = ∫ w, Fop w ∂μ := by
    unfold physMeanMapDeriv1
    rw [integral_sub hint_s1 (integrable_const modOp), integral_const, probReal_univ, one_smul]
  rw [hsub_int]
  let B_good : ℝ := C_good * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (effTheta hl c L i)⁻¹ ^ 0 * (D i : ℝ) ^ (-(1 / 64 : ℝ)))
  let B_bad : ℝ := (C_B + C_mod) * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ 6 * (D i : ℝ) ^ (6 / 64 : ℝ))
  have hgood_pt : ∀ w ∈ G, ‖Fop w‖ ≤ B_good := fun w hw => by
    rcases hw with ⟨hgood, hch, hpure⟩
    rcases hgood with ⟨href, hocc, hhaar⟩
    let sl := jointSlot (2 ^ L.N i) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Y_mat := conjugateSample hJ₀D w.2.2 w.2.1 Q₀
    let Y_blk := asBlocks sl Y_mat
    let nCell : Fin J₀ × Fin J → ℝ := fun u => Joint.size (FibreOf sl u)
    have hQ0_herm : Q₀.IsHermitian := href.2.2.2.2.2.2.2.2.1
    have hQ0_norm : ‖Q₀‖ ≤ Mbar := href.2.2.2.2.2.2.2.2.2
    have hsize : ∀ u, nStar ≤ nCell u := hnMin.2 w.2.2 hocc
    have hne : ∀ u, Nonempty (FibreOf sl u) := fun u => by
      have hpos : 0 < Fintype.card (FibreOf sl u) := by
        have : (0 : ℝ) < (Fintype.card (FibreOf sl u) : ℝ) := lt_of_lt_of_le hnStar_pos (hsize u)
        exact_mod_cast this
      exact Fintype.card_pos_iff.mp hpos
    have hdim : ∑ u : Fin J₀ × Fin J, nCell u = (D i : ℝ) := by
      dsimp only [D, nCell, Joint.size]
      have hcard : ∑ u : Fin J₀ × Fin J, Fintype.card (FibreOf sl u) = 2 ^ L.N i := by
        simpa using (Fintype.card_sigma (α := FibreOf sl)).symm.trans (Fintype.card_congr (rankEquiv sl))
      exact_mod_cast hcard
    have hnCell_nn : ∀ u, 0 ≤ nCell u / (D i : ℝ) := fun u => div_nonneg (Nat.cast_nonneg _) hDpos.le
    have hnCell_le1 : ∀ u, nCell u / (D i : ℝ) ≤ 1 := fun u =>
      (div_le_one hDpos).mpr ((Finset.single_le_sum (f := nCell) (fun v _ => Nat.cast_nonneg _) (Finset.mem_univ u)).trans_eq hdim)
    have hp_diff : ∀ u, |nCell u / (D i : ℝ) - nBar u / (D i : ℝ)| ≤ factoryOccTol L.N i := fun u => by
      rw [← sub_div, abs_div, abs_of_pos hDpos]
      calc |nCell u - nBar u| / (D i : ℝ) ≤ (factoryOccTol L.N i * nBar u) / (D i : ℝ) :=
            div_le_div_of_nonneg_right (hocc.2 u) hDpos.le
        _ = factoryOccTol L.N i * (nBar u / (D i : ℝ)) := by ring
        _ ≤ factoryOccTol L.N i := (mul_le_mul_of_nonneg_left (hnBar_le1 u) (by unfold factoryOccTol; positivity)).trans_eq (mul_one _)
    have hn0_pos : 0 < 2 ^ L.N i / J₀ := Nat.div_pos (Nat.le_of_dvd hDnat hJ₀D) hJ₀
    have hn0_eq : ((2 ^ L.N i / J₀ : ℕ) : ℝ) = (D i : ℝ) / (J₀ : ℝ) := by
      have hJ0p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
      have hmul : (J₀ : ℝ) * ((2 ^ L.N i / J₀ : ℕ) : ℝ) = (D i : ℝ) := by exact_mod_cast hD_eq.symm
      field_simp [hJ0p.ne']; linarith
    have hJ0_leK : (J₀ : ℝ) ≤ (J₀ : ℝ) * (J : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt hJ)
    -- Uniform `δ4, δ6` ceilings
    have hδ4_bd : (D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
        (1 + Cw4) * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
      have hw := hCw4 J₀ (Nat.succ_le_of_lt hJ₀)
      have hinvD : ((D i : ℝ) ^ 2)⁻¹ ≤ (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [Real.rpow_neg hDpos.le]; refine inv_anti₀ (Real.rpow_pos_of_pos hDpos _) ?_
        rw [show (D i : ℝ) ^ 2 = (D i : ℝ) ^ (2 : ℝ) by norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have h2 : wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
          Cw4 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [hn0_eq, div_pow, div_div_eq_mul_div, mul_comm _ ((J₀ : ℝ) ^ 2), div_eq_mul_inv]
        calc ((J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 4) * ((D i : ℝ) ^ 2)⁻¹
            ≤ ((J₀ : ℝ) ^ 2 * (Cw4 * (J₀ : ℝ) ^ Pw4)) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hinvD (by positivity) (by positivity)
          _ = Cw4 * (J₀ : ℝ) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by rw [pow_add]; ring
          _ ≤ Cw4 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ0_leK _) hCw4_nn) (by positivity)
      have h1 : (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [one_mul]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK_ge1)
      linarith
    have hδ6_bd : (D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
        (1 + Cw6) * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
      have hw := hCw6 J₀ (Nat.succ_le_of_lt hJ₀)
      have hinvD : ((D i : ℝ) ^ 2)⁻¹ ≤ (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [Real.rpow_neg hDpos.le]; refine inv_anti₀ (Real.rpow_pos_of_pos hDpos _) ?_
        rw [show (D i : ℝ) ^ 2 = (D i : ℝ) ^ (2 : ℝ) by norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have h2 : wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2 ≤
          Cw6 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [hn0_eq, div_pow, div_div_eq_mul_div, mul_comm _ ((J₀ : ℝ) ^ 2), div_eq_mul_inv]
        calc ((J₀ : ℝ) ^ 2 * wordErrBound J₀ Mbar 6) * ((D i : ℝ) ^ 2)⁻¹
            ≤ ((J₀ : ℝ) ^ 2 * (Cw6 * (J₀ : ℝ) ^ Pw6)) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hinvD (by positivity) (by positivity)
          _ = Cw6 * (J₀ : ℝ) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by rw [pow_add]; ring
          _ ≤ Cw6 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ0_leK _) hCw6_nn) (by positivity)
      have h1 : (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [one_mul]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK_ge1)
      linarith
    -- Entrywise calibrated-to-model bounds for `measA` and diagonal `measGamma` via `measA_and_measGamma_calib_diff_le` + `meas_raw_sub_model_schur_le`
    have hCdress_nn : 0 ≤ C_dress :=
      mul_nonneg (pow_nonneg (nativeGKernelUpper_pos hl).le 4) (pow_nonneg (qHermiteConst_pos hl).le 4)
    have hHtol_nn : 0 ≤ factoryHaarTol L.N i := by unfold factoryHaarTol; positivity
    have hA_diff : ∀ (η : HsHead s h) (u v : Fin J₀ × Fin J),
        ‖measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v -
          modelAMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v‖ ≤
        (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) + 4 * C_dress * (1 + Cw4)) *
          ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ := fun η u v => by
      have hc := (measA_and_measGamma_calib_diff_le hl hJ₀ hJ hMbar_pos.le hnStar_pos hCZ_pos.le nBar Q₀ w.2.2 w.2.1
        ⟨href, hocc, hhaar⟩ hsize (hZ_bd hJ₀ hJ w.2.2 η.toSub.property).1 (hZ_bd hJ₀ hJ w.2.2 η.toSub.property).2).1
      have hr := (meas_raw_sub_model_schur_le published hl hDnat hJ₀ hJ hn0_pos hJ₀D hJD w.2.2 hQ0_herm
        (t := (D i : ℝ) ^ (-(3 / 8 : ℝ))) (C_dress := C_dress * ((h : ℝ) + 1) ^ 8)
        hMbar_pos hQ0_norm hnStar_pos (Real.rpow_nonneg hDpos.le _) (mul_nonneg hCdress_nn (by positivity))
        hsize w.2.1 hpure η.toSub.property (fun a b c' d' => norm_cellDressedTensor_le hl hJ (s := s) η.toSub.val a b c' d')).1
      have h1 := (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans hc
      have h2 := (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans hr
      have hsp : measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v -
            modelAMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v =
          (measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v -
            measA (FibreOf sl) (D i : ℝ) Y_blk (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Y_mat)) u v) +
          (measA (FibreOf sl) (D i : ℝ) Y_blk (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Y_mat)) u v -
            modelAMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v) := by ring
      rw [hsp]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have ht1 : 4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 3 *
            ((D i : ℝ) / nStar) * factoryHaarTol L.N i * hsNorm s η.toSub.val ≤
          4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3) * ((h : ℝ) + 1) ^ 8 *
            ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ := by
        rw [hK_eq, hD_div_nStar, ← HsHead.norm_def]
        have hDpow : (D i : ℝ) ^ (3 / 64 : ℝ) * factoryHaarTol L.N i ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          unfold factoryHaarTol; rw [← Real.rpow_add hDpos]
          exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        have hKpow : ((J₀ : ℝ) * (J : ℝ)) ^ 3 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) :=
          pow_le_pow_right₀ hK_ge1 (by omega)
        have h1h8 : (1 : ℝ) ≤ ((h : ℝ) + 1) ^ 8 := one_le_pow₀ h1h
        calc _ = (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3)) * 1 * ((J₀ : ℝ) * (J : ℝ)) ^ 3 *
                ((D i : ℝ) ^ (3 / 64 : ℝ) * factoryHaarTol L.N i) * ‖η‖ := by ring
          _ ≤ (4 * C_Z * (Mbar + 1) ^ 3 * (2 * Mbar + 3)) * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) *
                (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ := by gcongr
          _ = _ := by ring
      have ht2 : 4 * (C_dress * ((h : ℝ) + 1) ^ 8) * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 4 *
            ((D i : ℝ) / nStar) ^ 2 * ((D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 4 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2) *
            hsNorm s η.toSub.val ≤
          4 * C_dress * (1 + Cw4) * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) *
            (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ := by
        rw [hK_eq, hD_div_nStar_sq, ← HsHead.norm_def]
        have hDpow : (D i : ℝ) ^ (6 / 64 : ℝ) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add hDpos]; exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        calc _ ≤ 4 * (C_dress * ((h : ℝ) + 1) ^ 8) * ((J₀ : ℝ) * (J : ℝ)) ^ 4 * (D i : ℝ) ^ (6 / 64 : ℝ) *
                ((1 + Cw4) * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ))) * ‖η‖ := by gcongr
          _ = 4 * C_dress * (1 + Cw4) * ((h : ℝ) + 1) ^ 8 *
                (((J₀ : ℝ) * (J : ℝ)) ^ 4 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw4 + 2)) *
                ((D i : ℝ) ^ (6 / 64 : ℝ) * (D i : ℝ) ^ (-(3 / 8 : ℝ))) * ‖η‖ := by ring
          _ ≤ 4 * C_dress * (1 + Cw4) * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ (4 + Pw4 + 2) *
                (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ := by
                rw [← pow_add, show 4 + (Pw4 + 2) = 4 + Pw4 + 2 by omega]; gcongr
      linarith
    have hG_diag_diff : ∀ (η : HsHead s h) (u v : Fin J₀ × Fin J),
        |measGamma (FibreOf sl) (D i : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v -
          (modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v).re| ≤
        (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) + 16 * C_dress ^ 2 * (1 + Cw6)) *
          ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ ^ 2 := fun η u v => by
      have hc := (measA_and_measGamma_calib_diff_le hl hJ₀ hJ hMbar_pos.le hnStar_pos hCZ_pos.le nBar Q₀ w.2.2 w.2.1
        ⟨href, hocc, hhaar⟩ hsize (hZ_bd hJ₀ hJ w.2.2 η.toSub.property).1 (hZ_bd hJ₀ hJ w.2.2 η.toSub.property).2).2
      have hr := (meas_raw_sub_model_schur_le published hl hDnat hJ₀ hJ hn0_pos hJ₀D hJD w.2.2 hQ0_herm
        (t := (D i : ℝ) ^ (-(3 / 8 : ℝ))) (C_dress := C_dress * ((h : ℝ) + 1) ^ 8)
        hMbar_pos hQ0_norm hnStar_pos (Real.rpow_nonneg hDpos.le _) (mul_nonneg hCdress_nn (by positivity))
        hsize w.2.1 hpure η.toSub.property (fun a b c' d' => norm_cellDressedTensor_le hl hJ (s := s) η.toSub.val a b c' d')).2
      have h1 := (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans hc
      have h2 := (norm_entry_le_schurMulCLM _ (hne u) (hne v)).trans hr
      have habs : |measGamma (FibreOf sl) (D i : ℝ)
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat))
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v -
            (modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v).re| ≤
          ‖((measGamma (FibreOf sl) (D i : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat))
              (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v : ℝ) : ℂ) -
            modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm
          (((measGamma (FibreOf sl) (D i : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat))
              (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v : ℝ) : ℂ) -
            modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v)
      have hsp : ((measGamma (FibreOf sl) (D i : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat))
              (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v : ℝ) : ℂ) -
            modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v =
          (((measGamma (FibreOf sl) (D i : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat))
              (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v : ℝ) : ℂ) -
           ((measGamma (FibreOf sl) (D i : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Y_mat))
              (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Y_mat)) u v : ℝ) : ℂ)) +
          (((measGamma (FibreOf sl) (D i : ℝ) (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Y_mat))
              (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Y_mat)) u v : ℝ) : ℂ) -
            modelGammaMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v) := by ring
      refine habs.trans (hsp ▸ (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_))
      have ht1 : 6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 3 *
            ((D i : ℝ) / nStar) * factoryHaarTol L.N i * hsNorm s η.toSub.val ^ 2 ≤
          6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3) * ((h : ℝ) + 1) ^ 16 *
            ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) * (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ ^ 2 := by
        rw [hK_eq, hD_div_nStar, ← HsHead.norm_def]
        have hDpow : (D i : ℝ) ^ (3 / 64 : ℝ) * factoryHaarTol L.N i ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          unfold factoryHaarTol; rw [← Real.rpow_add hDpos]
          exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        have hKpow : ((J₀ : ℝ) * (J : ℝ)) ^ 3 ≤ ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) :=
          pow_le_pow_right₀ hK_ge1 (by omega)
        have h1h16 : (1 : ℝ) ≤ ((h : ℝ) + 1) ^ 16 := one_le_pow₀ h1h
        calc _ = (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3)) * 1 * ((J₀ : ℝ) * (J : ℝ)) ^ 3 *
                ((D i : ℝ) ^ (3 / 64 : ℝ) * factoryHaarTol L.N i) * ‖η‖ ^ 2 := by ring
          _ ≤ (6 * C_Z ^ 2 * (Mbar + 1) ^ 5 * (2 * Mbar + 3)) * ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) *
                (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ ^ 2 := by gcongr
          _ = _ := by ring
      have ht2 : 16 * (C_dress * ((h : ℝ) + 1) ^ 8) ^ 2 * (Fintype.card (Fin J₀ × Fin J) : ℝ) ^ 6 *
            ((D i : ℝ) / nStar) ^ 2 * ((D i : ℝ) ^ (-(3 / 8 : ℝ)) + wordErrBound J₀ Mbar 6 / ((2 ^ L.N i / J₀ : ℕ) : ℝ) ^ 2) *
            hsNorm s η.toSub.val ^ 2 ≤
          16 * C_dress ^ 2 * (1 + Cw6) * ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) *
            (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ ^ 2 := by
        rw [hK_eq, hD_div_nStar_sq, ← HsHead.norm_def]
        have hDpow : (D i : ℝ) ^ (6 / 64 : ℝ) * (D i : ℝ) ^ (-(3 / 8 : ℝ)) ≤ (D i : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add hDpos]; exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        calc _ ≤ 16 * (C_dress * ((h : ℝ) + 1) ^ 8) ^ 2 * ((J₀ : ℝ) * (J : ℝ)) ^ 6 * (D i : ℝ) ^ (6 / 64 : ℝ) *
                ((1 + Cw6) * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2) * (D i : ℝ) ^ (-(3 / 8 : ℝ))) * ‖η‖ ^ 2 := by gcongr
          _ = 16 * C_dress ^ 2 * (1 + Cw6) * ((h : ℝ) + 1) ^ 16 *
                (((J₀ : ℝ) * (J : ℝ)) ^ 6 * ((J₀ : ℝ) * (J : ℝ)) ^ (Pw6 + 2)) *
                ((D i : ℝ) ^ (6 / 64 : ℝ) * (D i : ℝ) ^ (-(3 / 8 : ℝ))) * ‖η‖ ^ 2 := by ring
          _ ≤ 16 * C_dress ^ 2 * (1 + Cw6) * ((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ (6 + Pw6 + 2) *
                (D i : ℝ) ^ (-(1 / 8 : ℝ)) * ‖η‖ ^ 2 := by
                rw [← pow_add, show 6 + (Pw6 + 2) = 6 + Pw6 + 2 by omega]; gcongr
      linarith
    -- Entrywise magnitude bounds on `measA` and `modelAMat` (for `star a * b` telescoping)
    have hA_mag : ∀ (η : HsHead s h) (u v : Fin J₀ × Fin J),
        ‖measA (FibreOf sl) (D i : ℝ) Q_base (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) u v‖ ≤
          C_A * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D i : ℝ) ^ (6 / 64 : ℝ) * ‖η‖ ∧
        ‖modelAMat hl (D := 2 ^ L.N i) hJ nCell m η.toSub.val u v‖ ≤
          C_A * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D i : ℝ) ^ (6 / 64 : ℝ) * ‖η‖ := fun η u v => by
      have hgb := goodBranch_core hDpos hdim (isHermitian_asBlocks sl (conjugateSample_isHermitian hJ₀D w.2.2 w.2.1 hQ0_herm))
        (by rw [l2_opNorm_asBlocks]; exact (conjugateSample_opNorm_le hJ₀D w.2.2 w.2.1 Q₀).trans hQ0_norm) hMbar_pos.le
        href.2.2.2.2.1 href.2.2.2.2.2.1 hhaar.1 hhaar.2 href.2.2.2.2.2.2.2.1
      have hQ_eq : Q_base = calibrateBlocks (FibreOf sl) (D i : ℝ) (centerBlocks Y_blk) := by
        dsimp only [Q_base]; unfold factoryBaseBlocks; rw [dif_pos ⟨href, hocc, hhaar⟩]
      have hQ_norm : ‖Q_base‖ ≤ Mbar + 1 := by rw [hQ_eq]; exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hgb.1.norm
      have hQmat_herm : Q_mat.IsHermitian := isHermitian_unblocks sl (by rw [hQ_eq]; exact hgb.1.self_adjoint)
      have hQmat_norm : ‖Q_mat‖ ≤ Mbar + 1 := by rw [l2_opNorm_unblocks]; exact hQ_norm
      have h1h8 : (1 : ℝ) ≤ ((h : ℝ) + 1) ^ 8 := one_le_pow₀ h1h
      have hK2 : (1 : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 2 := one_le_pow₀ hK_ge1
      constructor
      · unfold measA projCoeff
        by_cases hc0 : u ≠ v ∧ 0 < prescribedMass (FibreOf sl) (D i : ℝ) u v
        · rw [if_pos hc0, norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.2.le]
          have hZ_le : ‖asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)‖ ≤
              C_Z * (Mbar + 1) ^ 3 * ‖η‖ := by
            rw [l2_opNorm_asBlocks, HsHead.norm_def]
            have hηnn : 0 ≤ hsNorm s η.toSub.val := hsNorm_nonneg s η.toSub.val
            exact ((hZ_bd hJ₀ hJ w.2.2 η.toSub.property).1 hQmat_herm).trans (by gcongr)
          have hbd := (hsInner_rows_div_mass_le hDpos hnStar_pos hsize Q_base
            (asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 η.toSub.val Q_mat)) hc0.1)
          have hD36 : (D i : ℝ) / nStar ≤ (D i : ℝ) ^ (6 / 64 : ℝ) := by
            rw [hD_div_nStar]; exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          calc _ ≤ (D i : ℝ) ^ (6 / 64 : ℝ) * (Mbar + 1) * (C_Z * (Mbar + 1) ^ 3 * ‖η‖) :=
                hbd.trans (mul_le_mul (mul_le_mul hD36 hQ_norm (norm_nonneg _) (by positivity)) hZ_le (norm_nonneg _) (by positivity))
            _ = (C_Z * (Mbar + 1) ^ 4) * 1 * 1 * (D i : ℝ) ^ (6 / 64 : ℝ) * ‖η‖ := by ring
            _ ≤ C_A * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D i : ℝ) ^ (6 / 64 : ℝ) * ‖η‖ := by
                have hCA : C_Z * (Mbar + 1) ^ 4 ≤ C_A := by dsimp only [C_A]; linarith [show 0 ≤ 4 * C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 by positivity]
                gcongr
        · rw [if_neg hc0, norm_zero]; positivity
      · unfold modelAMat
        by_cases hc0 : u ≠ v ∧ 0 < nCell u / (D i : ℝ) ∧ 0 < nCell v / (D i : ℝ)
        · rw [if_pos hc0, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg (mul_pos hc0.2.1 hc0.2.2).le]
          have hinv : (nCell u / (D i : ℝ) * (nCell v / (D i : ℝ)))⁻¹ ≤ (D i : ℝ) ^ (6 / 64 : ℝ) :=
            hinv_of_ge (div_le_div_of_nonneg_right (hsize u) hDpos.le) (div_le_div_of_nonneg_right (hsize v) hDpos.le)
          have hsum : ‖∑ a, ∑ b, cellDressedTensor hl hJ η.toSub.val u a b v *
              geodesicWordMean (2 ^ L.N i / J₀) nCell m [.joint u, .joint a, .joint b, .joint v]‖ ≤
              ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (C_dress * ((h : ℝ) + 1) ^ 8 * ‖η‖ * ((Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4)) := by
            refine (norm_sum_le _ _).trans ?_
            calc ∑ a : Fin J₀ × Fin J, ‖_‖
                ≤ ∑ _a : Fin J₀ × Fin J, ∑ _b : Fin J₀ × Fin J,
                    (C_dress * ((h : ℝ) + 1) ^ 8 * ‖η‖ * ((Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4)) := by
                  refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
                  rw [norm_mul]
                  have hwl : [.joint u, .joint a, .joint b, .joint v] =
                      List.ofFn fun r : Fin 4 => WordFactor.joint (![u, a, b, v] r) := by simp [List.ofFn_succ]
                  rw [hwl]
                  exact mul_le_mul (norm_cellDressedTensor_le hl hJ η.toSub.val u a b v)
                    (hgeod_bd (by omega) nCell hnCell_nn hnCell_le1 ![u, a, b, v]) (norm_nonneg _) (by positivity)
              _ = _ := by simp; ring
          have hCA : 4 * C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4 ≤ C_A := by
            dsimp only [C_A]; linarith [show 0 ≤ C_Z * (Mbar + 1) ^ 4 by positivity]
          calc 4 * (nCell u / (D i : ℝ) * (nCell v / (D i : ℝ)))⁻¹ * ‖_‖
              ≤ 4 * (D i : ℝ) ^ (6 / 64 : ℝ) * (((J₀ : ℝ) * (J : ℝ)) ^ 2 *
                  (C_dress * ((h : ℝ) + 1) ^ 8 * ‖η‖ * ((Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num)) hsum (norm_nonneg _) (by positivity)
            _ = (4 * C_dress * (Fintype.card (RootedCactus 4) : ℝ) * M_cum ^ 4) *
                  ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D i : ℝ) ^ (6 / 64 : ℝ) * ‖η‖ := by ring
            _ ≤ C_A * ((h : ℝ) + 1) ^ 8 * ((J₀ : ℝ) * (J : ℝ)) ^ 2 * (D i : ℝ) ^ (6 / 64 : ℝ) * ‖η‖ := by gcongr
        · rw [if_neg hc0, norm_zero]; positivity
    -- Now prove the bilinear `realInner4` bound for `Fop w` and lift via `hsOp_norm_le_of_realInner4_le`!
    have hbil : ∀ χ ξ : HsHead s h,
        |realInner4 χ.toSub.val (Fop w ξ).toSub.val| ≤
          C_good * (((h : ℝ) + 1) ^ 16 * ((J₀ : ℝ) * (J : ℝ)) ^ P_K * (D i : ℝ) ^ (-(1 / 64 : ℝ))) * ‖χ‖ * ‖ξ‖ := fun χ ξ => by
      have hinner : realInner4 χ.toSub.val (Fop w ξ).toSub.val =
          realInner4 χ.toSub.val (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0 ξ).toSub.val -
          realInner4 χ.toSub.val (modOp ξ).toSub.val := by
        dsimp only [Fop]; simp only [ContinuousLinearMap.sub_apply, HsHead.sub_toSub, Submodule.coe_sub]
        unfold realInner4; simp_rw [Pi.sub_apply, mul_sub, Complex.sub_re, Finset.sum_sub_distrib]
      rw [hinner, sampleFourCycleDeriv1_zero_inner_eq hl hN1 hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i)
        nBar Q₀ s h A_star G_star w χ ξ, if_pos ⟨⟨href, hocc, hhaar⟩, hch⟩]
      dsimp only [modOp, modelDerivHsOp]
      rw [hsOpOfLinearMap_apply, realInner4_modelDerivOp hl hJ nBar m h χ.toSub ξ.toSub]
      -- Split into (1) `sample(nCell) - modelDerivForm(nCell)` and (2) `modelDerivForm(nCell) - modelDerivForm(nBar)`!
      let Z_χ := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 χ.toSub.val Q_mat)
      let Z_ξ := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 ξ.toSub.val Q_mat)
      have hterm1 := measDerivForm_sub_modelDerivForm_le (P_K := P_K) (Pw4 := Pw4) (Pw6 := Pw6)
        hl published hDnat hJ₀ hJ hn0_pos hJ₀D hJD w.2.2 Q₀ hQ0_herm
        hMbar_pos hQ0_norm hCZ_pos hCdress_nn hCA_nn hCw4_nn hCw6_nn (hCw6 J₀ (Nat.succ_le_of_lt hJ₀))
        (by dsimp only [P_K]; omega) Q_base Q_mat nCell rfl hnCell_nn hnCell_le1 hDpos hD1 hn0_eq hK_eq hK_ge1 hJ0_leK
        hA_diff hG_diag_diff hA_mag rfl χ ξ
      have hocc_nn : 0 ≤ factoryOccTol L.N i := by unfold factoryOccTol; positivity
      have hocc_le1 : factoryOccTol L.N i ≤ 1 := by
        unfold factoryOccTol
        exact (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : -(1 / 8 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
      have hocc_leD : factoryOccTol L.N i ≤ (D i : ℝ) ^ (-(1 / 64 : ℝ)) := by
        unfold factoryOccTol; exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have hD_comb : (D i : ℝ) ^ (6 / 64 : ℝ) * factoryOccTol L.N i ≤ (D i : ℝ) ^ (-(1 / 64 : ℝ)) := by
        unfold factoryOccTol; rw [← Real.rpow_add hDpos]
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have hnBar_ge : ∀ u, nStar ≤ nBar u := fun u => by linarith only [hnMin.1 u, hnStar_pos]
      have hterm2 := modelDerivForm_nCell_sub_nBar_le (P_K := P_K) hl hJ₀ hJ hD_eq hDpos hD1 hK_ge1
        (by dsimp only [P_K]; omega) nCell nBar m hMcum1 hocc_nn hocc_le1 hocc_leD hD_comb
        hnStar_pos rfl hCdress_nn hsize hnBar_ge hnCell_nn hnCell_le1 hnBar_nn hnBar_le1
        hocc.2 hp_diff hinv_of_ge hm_cyc hm_bd hgeod_bd χ ξ
      have hsp_f : (∑ u, ∑ v, (nCell u / (D i : ℝ)) * (nCell v / (D i : ℝ)) *
            (measGamma (FibreOf sl) (D i : ℝ) Z_χ Z_ξ u v -
              (star (measA (FibreOf sl) (D i : ℝ) Q_base Z_χ u v) * measA (FibreOf sl) (D i : ℝ) Q_base Z_ξ u v).re)) -
            modelDerivForm hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val ξ.toSub.val =
          ((∑ u, ∑ v, (nCell u / (D i : ℝ)) * (nCell v / (D i : ℝ)) *
            (measGamma (FibreOf sl) (D i : ℝ) Z_χ Z_ξ u v -
              (star (measA (FibreOf sl) (D i : ℝ) Q_base Z_χ u v) * measA (FibreOf sl) (D i : ℝ) Q_base Z_ξ u v).re)) -
            modelDerivForm hl (D := 2 ^ L.N i) hJ nCell m χ.toSub.val ξ.toSub.val) +
          (modelDerivForm hl (D := 2 ^ L.N i) hJ nCell m χ.toSub.val ξ.toSub.val -
            modelDerivForm hl (D := 2 ^ L.N i) hJ nBar m χ.toSub.val ξ.toSub.val) := by ring
      rw [hsp_f]
      exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp only [C_good]; ring))
    refine (hsOp_norm_le_of_realInner4_le (Fop w) (mul_nonneg hCgood_nn (by positivity)) hbil).trans_eq ?_
    dsimp only [B_good, P_h]; simp only [pow_zero, mul_one, pow_add]; ring
  have hbad_pt : ∀ w, ‖Fop w‖ ≤ B_bad := fun w => by
    have hs_bd := (hB_bd hN1 hJ₀ hJ (factoryHaarTol L.N i) (factoryOccTol L.N i)
      nBar Q₀ h w (ξ := 0) (by simp [(chartFixedRadius_pos A_star G_star).le])).2.1
    have h1 : ‖sampleFourCycleDeriv1 hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0‖ ≤
        C_B * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ 6 * (D i : ℝ) ^ (6 / 64 : ℝ)) := by
      have hhh : ((h : ℝ) + 1) ^ (4 * s + 8) ≤ ((h : ℝ) + 1) ^ P_h := pow_le_pow_right₀ h1h (by dsimp only [P_h]; omega)
      have hK6 : (1 : ℝ) ≤ ((J₀ : ℝ) * (J : ℝ)) ^ 6 := one_le_pow₀ hK_ge1
      have hD6 : (1 : ℝ) ≤ (D i : ℝ) ^ (6 / 64 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      refine hs_bd.trans ?_
      calc C_B * ((h : ℝ) + 1) ^ (4 * s + 8)
          = C_B * (((h : ℝ) + 1) ^ (4 * s + 8) * 1 * 1) := by ring
        _ ≤ C_B * (((h : ℝ) + 1) ^ P_h * ((J₀ : ℝ) * (J : ℝ)) ^ 6 * (D i : ℝ) ^ (6 / 64 : ℝ)) := by gcongr
    calc ‖Fop w‖ ≤ ‖sampleFourCycleDeriv1 hl hJ₀ hJ Mbar (factoryHaarTol L.N i) (factoryOccTol L.N i) nBar Q₀ s h A_star G_star w 0‖ + ‖modOp‖ :=
          norm_sub_le _ _
      _ ≤ B_bad := by dsimp only [B_bad]; linarith [hmodOp_norm]
  have hBg_nn : 0 ≤ B_good := mul_nonneg hCgood_nn (by positivity)
  refine (norm_integral_le_good_bad hint_F G hBg_nn hgood_pt hbad_pt).trans_eq ?_
  dsimp only [B_good, B_bad, G, Set.compl_def]; rfl

end CellToModelZeroAndDeriv1

/-! ### Section 4: Head-Uniform Native Inverse Return on `DF_D^cell(0)` -/

section CellDerivZeroUniformInverse

/-- **Neumann Perturbation Lemma on `HsOp s h`:**
if `e₀ : HsHead s h ≃L[ℝ] HsHead s h` has `‖e₀.symm‖ ≤ B` (`0 < B`) and
`‖T - e₀.toContinuousLinearMap‖ ≤ (2 * B)⁻¹`, then `T` is a continuous linear equivalence
with `‖e.symm‖ ≤ 2 * B`. -/
theorem continuousLinearEquiv_of_pert {s h : ℕ} (e₀ : HsHead s h ≃L[ℝ] HsHead s h)
    {B : ℝ} (hB : 0 < B) (hinv_le : ‖e₀.symm.toContinuousLinearMap‖ ≤ B)
    {T : HsOp s h} (hpert : ‖T - e₀.toContinuousLinearMap‖ ≤ (2 * B)⁻¹) :
    ∃ e : HsHead s h ≃L[ℝ] HsHead s h,
      e.toContinuousLinearMap = T ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 2 * B := by
  let S : HsOp s h := e₀.symm.toContinuousLinearMap
  let Δ : HsOp s h := -(S.comp (T - e₀.toContinuousLinearMap))
  have hΔ_le : ‖Δ‖ ≤ 1 / 2 := by
    dsimp only [Δ, S]; rw [norm_neg]
    calc ‖e₀.symm.toContinuousLinearMap.comp (T - e₀.toContinuousLinearMap)‖
        ≤ ‖e₀.symm.toContinuousLinearMap‖ * ‖T - e₀.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * (2 * B)⁻¹ := mul_le_mul hinv_le hpert (norm_nonneg _) hB.le
      _ = 1 / 2 := by field_simp [hB.ne']
  have hΔ_lt : ‖Δ‖ < 1 := lt_of_le_of_lt hΔ_le (by norm_num)
  let u : (HsOp s h)ˣ := Units.oneSub Δ hΔ_lt
  have hu_val : (u : HsOp s h) = 1 - Δ := rfl
  have hu_eq : (u : HsOp s h) = S.comp T := by
    rw [hu_val]; dsimp only [Δ, S]
    ext v; simp [ContinuousLinearMap.comp_apply]
  have hu_inv_norm : ‖(u⁻¹ : (HsOp s h)ˣ).val‖ ≤ 2 := by
    have hmul : (1 - Δ) * (u⁻¹ : (HsOp s h)ˣ).val = 1 := u.mul_inv
    have heq : (u⁻¹ : (HsOp s h)ˣ).val = 1 + Δ * (u⁻¹ : (HsOp s h)ˣ).val := by
      rw [sub_mul, one_mul] at hmul; exact eq_add_of_sub_eq hmul
    have hnorm1 : ‖(1 : HsOp s h)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    have hle : ‖(u⁻¹ : (HsOp s h)ˣ).val‖ ≤ 1 + (1 / 2) * ‖(u⁻¹ : (HsOp s h)ˣ).val‖ := by
      conv_lhs => rw [heq]
      refine (norm_add_le _ _).trans (add_le_add hnorm1 ?_)
      exact (ContinuousLinearMap.opNorm_comp_le Δ _).trans (mul_le_mul_of_nonneg_right hΔ_le (norm_nonneg _))
    linarith
  let T_inv : HsOp s h := (u⁻¹ : (HsOp s h)ˣ).val.comp S
  have hleft : T_inv.comp T = 1 := by
    dsimp only [T_inv]
    rw [ContinuousLinearMap.comp_assoc, ← hu_eq]
    exact u.inv_mul
  have hright : T.comp T_inv = 1 := by
    have h1 : S.comp (T.comp T_inv) = S := by
      rw [← ContinuousLinearMap.comp_assoc, ← hu_eq]
      dsimp only [T_inv]
      rw [← ContinuousLinearMap.comp_assoc]
      have hmul : (u : HsOp s h) * (u⁻¹ : (HsOp s h)ˣ).val = 1 := u.mul_inv
      change ((u : HsOp s h) * (u⁻¹ : (HsOp s h)ˣ).val).comp S = S
      rw [hmul]; exact ContinuousLinearMap.id_comp S
    apply ContinuousLinearMap.ext; intro v
    have hv := ContinuousLinearMap.ext_iff.mp h1 v
    exact e₀.symm.injective (by simpa [S, ContinuousLinearMap.comp_apply] using hv)
  let e : HsHead s h ≃L[ℝ] HsHead s h :=
    { toLinearEquiv :=
        { toFun := T
          invFun := T_inv
          map_add' := T.map_add
          map_smul' := T.map_smul
          left_inv := fun v => by simpa [ContinuousLinearMap.comp_apply] using ContinuousLinearMap.ext_iff.mp hleft v
          right_inv := fun v => by simpa [ContinuousLinearMap.comp_apply] using ContinuousLinearMap.ext_iff.mp hright v }
      continuous_toFun := T.continuous
      continuous_invFun := T_inv.continuous }
  refine ⟨e, by ext v; rfl, ?_⟩
  have hsymm_eq : e.symm.toContinuousLinearMap = T_inv := by ext v; rfl
  rw [hsymm_eq]
  calc ‖T_inv‖ ≤ ‖(u⁻¹ : (HsOp s h)ˣ).val‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2 * B := mul_le_mul hu_inv_norm hinv_le (norm_nonneg _) (by norm_num)

/-- **Master M4B.3b File 1 Endpoint (`cellDerivZero_uniform_hs_inverse`):**
combines superpolynomial admission + `pureCellConcEvent`, zero-order cell convergence `F_D^cell(0) → 0`,
first-derivative convergence `DF_D^cell(0) → T_{h,θ}`, and the head-uniform inverse return
`‖DF_D^cell(0)⁻¹‖ ≤ 4 * I_s` for EVERY sublogarithmic head schedule `hSeq`. -/
theorem cellDerivZero_uniform_hs_inverse {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (published : MeckesMeckesCor17) (L : ComplexLaboratory lam)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ)
    (hsub : Tendsto (fun i => (hSeq i : ℝ) / Real.log (((2 ^ L.N i : ℕ) : ℝ))) atTop (𝓝 0)) :
    ∃ I_s : ℝ, 0 < I_s ∧
      Tendsto (fun i => ‖physMeanMap (c := c) hl L s hSeq (effAStar hl hs) (effGStar hl hs) i 0‖) atTop (𝓝 0) ∧
      Tendsto (fun i =>
        ‖physMeanMapDeriv1 (c := c) hl L s hSeq (effAStar hl hs) (effGStar hl hs) i 0 -
          cyclicTOpHs hl s (hSeq i) (effTheta hl c L i)‖) atTop (𝓝 0) ∧
      (∀ᶠ i in atTop,
        ∃ e : HsHead s (hSeq i) ≃L[ℝ] HsHead s (hSeq i),
          e.toContinuousLinearMap = physMeanMapDeriv1 (c := c) hl L s hSeq (effAStar hl hs) (effGStar hl hs) i 0 ∧
          ‖e.symm.toContinuousLinearMap‖ ≤ 4 * I_s) := by
  have hzero := cellMeanMap_zero_tendsto_zero hl hc published L hs hSeq hsub
  have hderiv := cellDerivZero_sub_native_tendsto_zero hl hc published L hs hSeq hsub
  obtain ⟨c₀, I_s, θ_star, C_0, C_s, _, hIs, hθ_star, _, _, hinv⟩ := cyclicTOp_uniform_hs_inverse hl s
  refine ⟨I_s, hIs, hzero, hderiv, ?_⟩
  filter_upwards [eff_eq_selected_eventually hl hc L,
    (eff_theta_tendsto_zero hl hc L).eventually (Iic_mem_nhds hθ_star),
    hderiv.eventually (Iic_mem_nhds (show (0 : ℝ) < (2 * (2 * I_s))⁻¹ by positivity))] with i heff hθ_le hpert
  have hθ0 : 0 ≤ effTheta hl c L i := by
    rw [heff.2.2.2.1]; exact (slowScheduleTheta_pos (selectedEpsilonTotal_pos hl L i) _).le
  obtain ⟨e_nat, he_eq, he_inv⟩ := (hinv (hSeq i) (effTheta hl c L i) hθ0 hθ_le).2.2.2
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
  have hpert' : ‖physMeanMapDeriv1 (c := c) hl L s hSeq (effAStar hl hs) (effGStar hl hs) i 0 -
      e₀.toContinuousLinearMap‖ ≤ (2 * (2 * I_s))⁻¹ := by rwa [he0_eq]
  obtain ⟨e, he1, he2⟩ := continuousLinearEquiv_of_pert e₀ (by positivity : 0 < 2 * I_s) he0_inv hpert'
  exact ⟨e, he1, he2.trans_eq (by ring)⟩

end CellDerivZeroUniformInverse

end SixBirdsBH.Replica.Gravitational.WallChart
