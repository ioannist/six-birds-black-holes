import SixBirdsBH.Replica.Gravitational.WallPinchLimit

/-!
# M4C.2 File 4: Terminal Single-Witness Native Return & Posterior (`WallPinchPosterior`)

Assembles M4C.1 (`m4c1_avgTrace_sub_pinchConnected_tendsto_zero`) with `WallPinchBound`,
`WallPinchTransport`, and `WallPinchLimit`:

1. `m4c2_avgTrace_tendsto_nativeConst`: proves `avgTrace p (μ i) (g i) ... → pinchNativeConst hl p`
   for any measurable `g` staying in `[-chamber lam, chamber lam]` a.e. and close to
   `classicalLocation hl` off `bad hl D`, and any admissible measurable profile sequence `ξ_coeff`
   with `hsNorm s (ξ_coeff i X) ≤ t_seq i → 0`. Failed samples (`pinchGoodEventᶜ` and `bad`) are
   priced explicitly using the established envelopes and vanishing probabilities (never conditioned away).
2. `m4c2_selected_physical_root_return`: unpacks `m4b4_selected_physical_root_return` **EXACTLY ONCE**
   (preserving one single tag-independent witness `(ξ_b, v_star)` across all conclusions!), feeds it
   into `m4c2_avgTrace_tendsto_nativeConst` with `t_D = min r_s (‖ξ_b‖ + D^{-3/4})`, and returns:
   - `avgTrace → pinchNativeConst hl p` for all smooth `p : Tags` (`0 < p.Φ`, `0 < p.Ω`, `C²` tags),
   - the unrestricted constant-coefficient WIDTH return (`D * (avgFirst - leadingOne) → 0` and
     `D * (avgSecond - leadingTwo) → pinchNativeConst hl p`, without `0 < leadingOne hl p`), and
   - the conditional posterior return gated strictly on `0 < leadingOne hl p`.
-/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Replica.Gravitational.WallRoot
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity

set_option maxHeartbeats 800000

local instance instPinchPostMeasMat {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance instPinchPostBorelMat {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance instPinchPostCompactU {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance instPinchPostProbHaar {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance instPinchPostMeasPerm {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance instPinchPostSingPerm {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) :=
  ⟨fun _ => trivial⟩

section GeneralTraceLimit

/-- Integral of a permutation-only function under `factoryMeasure` equals its `interchangeExpect`. -/
private theorem integral_factoryMeasure_perm {lam : ℝ} (hl : 0 < lam) {D J₀ : ℕ} (hD : 2 ≤ D)
    {L : ℝ} (hL : 0 ≤ L) (r : Fin D → Fin D → ℝ) (Φ : Equiv.Perm (Fin D) → ℝ) :
    (∫ ω : FactorySpace D J₀, Φ ω.2.2 ∂factoryMeasure lam D J₀ L r) =
      interchangeExpect L r Φ := by
  haveI : IsProbabilityMeasure (law lam D) := WallInverse.probability hl hD
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin J₀ => frameHaar (I := Fin (D / J₀))) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (interchangeMeasure D L r) := interchangeMeasure_isProbability hL r
  have hmp : MeasurePreserving (fun ω : FactorySpace D J₀ => ω.2.2)
      (factoryMeasure lam D J₀ L r) (interchangeMeasure D L r) :=
    measurePreserving_snd.comp measurePreserving_snd
  rw [← integral_interchangeMeasure_eq_expect hL r Φ, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable
      ((show Measurable Φ from fun _ _ => MeasurableSet.of_discrete).aestronglyMeasurable)]

/-- **General Native `avgTrace → pinchNativeConst` Limit (M4C.2):**
combines `m4c1_avgTrace_sub_pinchConnected_tendsto_zero`, `WallPinchBound`, `WallPinchTransport`,
and `WallPinchLimit` for any single witness `(g, ξ_coeff)` with uniform radius `t_seq → 0`. -/
theorem m4c2_avgTrace_tendsto_nativeConst (published : MeckesMeckesCor17)
    {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) {s : ℕ} (hs : 2 ≤ s)
    (L : ComplexLaboratory lam) (hSeq : ℕ → ℕ)
    (g : ∀ i, (Fin (2 ^ L.N i) → ℝ) → Fin (2 ^ L.N i) → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_ch : ∀ᶠ i in atTop, ∀ᵐ X ∂WallInverse.law lam (2 ^ L.N i), ∀ k, |g i X k| ≤ chamber lam)
    (r_X : ℕ → ℝ) (hrX_nn : ∀ i, 0 ≤ r_X i) (hrX_zero : Tendsto r_X atTop (𝓝 0))
    (hg_close : ∀ᶠ i in atTop, ∀ᵐ X ∂WallInverse.law lam (2 ^ L.N i),
      X ∉ bad hl (2 ^ L.N i) →
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹) * ∑ k : Fin (2 ^ L.N i), |g i X k - classicalLocation hl k| ≤ r_X i)
    (hbad_zero : Tendsto (fun i => (WallInverse.law lam (2 ^ L.N i) (bad hl (2 ^ L.N i))).toReal)
      atTop (𝓝 0))
    (ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ)
    (hξ_meas : ∀ i, Measurable (ξ_coeff i))
    (hξ_hc : ∀ i X, IsHermCyclic (hSeq i) (ξ_coeff i X))
    (hξ_rad : ∀ i X, hsNorm s (ξ_coeff i X) ≤ chartFixedRadius (effAStar hl hs) (effGStar hl hs))
    (t_seq : ℕ → ℝ) (ht_nn : ∀ i, 0 ≤ t_seq i)
    (ht_rad : ∀ i, t_seq i ≤ chartFixedRadius (effAStar hl hs) (effGStar hl hs))
    (ht_bd : ∀ᶠ i in atTop, ∀ X, hsNorm s (ξ_coeff i X) ≤ t_seq i)
    (ht_zero : Tendsto t_seq atTop (𝓝 0))
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω) (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂) :
    let μ := effFactoryMeasure hl c L
    let slotFn : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
        Fin (2 ^ L.N i) → Fin (effJ0 hl c L i) × Fin (effJ hl c L i) :=
      fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)
    let q0 : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
        Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
      fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i)
        (effAStar hl hs) (effGStar hl hs) (ξ_coeff i)
    Tendsto (fun i => avgTrace p (μ i) (g i) lam (fun w => w.1) (slotFn i) (q0 i))
      atTop (𝓝 (pinchNativeConst hl p)) := by
  intro μ slotFn q0
  let A_star := effAStar hl hs
  let G_star := effGStar hl hs
  have hA_nn : 0 ≤ A_star := (effAStar_pos hl hs).le
  have hG_nn : 0 ≤ G_star := (effGStar_pos hl hs).le
  have hm4c1 := m4c1_avgTrace_sub_pinchConnected_tendsto_zero published hl hc hs L hSeq g hg_meas hg_ch
    ξ_coeff hξ_meas hξ_hc hξ_rad p hΦ hΩ h₁ h₂
  have hsup0 : Tendsto (fun i =>
      (μ i (pinchGoodEvent (c := c) hl L hs hSeq i)ᶜ).toReal) atTop (𝓝 0) := by
    have hsup := eff_goodAdmitted_chartEventE_pure12_compl_superpoly hl hs published hc L hSeq 0
    simp only [pow_zero, one_mul] at hsup
    refine hsup.congr' (Eventually.of_forall fun i => congrArg ENNReal.toReal (congrArg (μ i) ?_))
    ext ω; simp [pinchGoodEvent]
  have hJ0_top : Tendsto (fun i => effJ0 hl c L i) atTop atTop := by
    have hsel : Tendsto (fun i => 2 ^ selectedStage hl L i) atTop atTop :=
      (Nat.tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp (selectedStage_tendsto_atTop hl L)
    exact hsel.congr' ((eff_eq_selected_eventually hl hc L).mono fun i h => h.2.1.symm)
  have hJ_top : Tendsto (fun i => effJ hl c L i) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hJ0_top
    filter_upwards [eff_eq_selected_eventually hl hc L] with i h
    rw [h.2.1, h.2.2.1, slotsAt_eq_pow]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have hquad_lim := pinchQuadRatio_tendsto_nativeConst hl p hΦ hΩ h₁ h₂ (effJ0_pos hl c L) hJ0_top
  obtain ⟨C_p, M_p, hCp_pos, hMp1, hpinch_bd⟩ := exists_pinch_cactus_uniform_bounds hl
  obtain ⟨C_dress, hCd_pos, hdress_r1⟩ := cellDressedTensor_hasRank1Approx hl hs
  obtain ⟨A, Lm, m, M_th, hA, hLm, hm, hMth, hth, hw, huc⟩ :=
    physical_weights_uc_on_chamber hl p hΦ hΩ h₁ h₂
  let M₄ : ℝ := (nativeQCumulant_chebRep hl 4).norm
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (nativeQCumulantDensity_abs_le hl (k := 4)
    (xs := fun _ => 0) fun _ => ⟨by linarith [radius_pos hl], (radius_pos hl).le⟩)
  let B_F : ℝ := A * Lm / m
  have hBF_nn : 0 ≤ B_F := div_nonneg (mul_nonneg hA hLm) hm.le
  let K_e : ℝ := max 2 (4 * C_dress * chartFixedRadius A_star G_star)
  have hKe_nn : 0 ≤ K_e := le_trans zero_le_two (le_max_left _ _)
  let hdisp_lim := eff_interchangeExpect_l1_disp_tendsto_zero hl hc L
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  have hε_zero : Tendsto (selectedEpsilonTotal hl L) atTop (𝓝 0) :=
    selectedEpsilonTotal_tendsto_zero hl L
  have hmesh_zero : Tendsto (fun i => coarseMeshDiam hl (effJ0_pos hl c L i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => coarseMeshDiam_nonneg hl (effJ0_pos hl c L i))
      (fun i => coarseMeshDiam_le hl (effJ0_pos hl c L i))
      (by simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (tendsto_natCast_atTop_atTop.comp hJ0_top)).const_mul (quantileWidthConst hl))
  have hJ_inv_zero : Tendsto (fun i => (effJ hl c L i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hJ_top)
  have hKD_zero : Tendsto (fun i =>
      ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) / ((2 ^ L.N i : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hDr_top)
    filter_upwards [eff_card_joint_rpow_le_eventually hl hc L (by norm_num : (0 : ℝ) < 1 / 2),
      hDr_top.eventually (eventually_gt_atTop 0)] with i hK hDp
    have hKeq : (Fintype.card (Fin (effJ0 hl c L i) × Fin (effJ hl c L i)) : ℝ) =
        (effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ) := by simp
    rw [hKeq] at hK
    calc ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) / ((2 ^ L.N i : ℕ) : ℝ)
        ≤ ((2 ^ L.N i : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((2 ^ L.N i : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hK hDp.le
      _ = ((2 ^ L.N i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hDp]; norm_num
  -- Deterministic upper bound on `ε_c i` and `hm1` on `prefixReady ∧ selectedQ0_refAdmitted`.
  have href_ev : ∀ᶠ i in atTop,
      let hJ₀ := effJ0_pos hl c L i
      let hJ₀D := effJ0_dvd hl c L i
      let m_i := coarseMoment hJ₀D (effQ0 hl c L i)
      (∀ α : Fin 1 → Fin (effJ0 hl c L i), normCumulantArray (effJ0 hl c L i) m_i 1 α = 0) ∧
      coarseArrayDiscrepancy (effJ0 hl c L i) m_i (nativeCoarseMoment hl hJ₀) ≤ selectedEpsilonTotal hl L i ∧
      coarseArrayDiscrepancy (effJ0 hl c L i) m_i (nativeCoarseMoment hl hJ₀) ≤ 1 ∧
      (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2 ≤ selectedEpsilonTotal hl L i := by
    filter_upwards [prefixReady_eventually hl hc L, selectedQ0_refAdmitted_eventually hl hc L,
      eff_eq_selected_eventually hl hc L,
      hε_zero.eventually (Iic_mem_nhds zero_lt_one)] with i hpr hsel heff hε1
    dsimp only
    have hcal : CoarseBlockCalibrated (effJ0_dvd hl c L i) (effQ0 hl c L i) := by
      obtain ⟨hdiv_s, hcal_s⟩ := hsel.2
      have hgen : ∀ {a b : ℕ} (hab : a = b) (ha : a ∣ 2 ^ L.N i) (hb : b ∣ 2 ^ L.N i),
          CoarseBlockCalibrated hb (selectedQ0 hl c L i) → CoarseBlockCalibrated ha (effQ0 hl c L i) := by
        intro _ _ hab _ _ h'; subst hab; exact h'
      exact hgen heff.2.1 _ hdiv_s hcal_s
    have hdisc_sel : coarseArrayDiscrepancy (effJ0 hl c L i)
        (coarseMoment (effJ0_dvd hl c L i) (effQ0 hl c L i))
        (nativeCoarseMoment hl (effJ0_pos hl c L i)) ≤ selectedEpsilonTotal hl L i := by
      have hgen : ∀ {a b : ℕ} (hab : a = b) (ha0 : 0 < a) (hb0 : 0 < b) (ha : a ∣ 2 ^ L.N i) (hb : b ∣ 2 ^ L.N i),
          coarseArrayDiscrepancy b (coarseMoment hb (selectedQ0 hl c L i)) (nativeCoarseMoment hl hb0) ≤ selectedEpsilonTotal hl L i →
          coarseArrayDiscrepancy a (coarseMoment ha (effQ0 hl c L i)) (nativeCoarseMoment hl ha0) ≤ selectedEpsilonTotal hl L i := by
        intro _ _ hab _ _ _ _ h'; subst hab; exact h'
      refine hgen heff.2.1 (effJ0_pos hl c L i) (Nat.two_pow_pos _) _
        (by simpa [Quenched.dimension] using hpr.2.1.choose) ?_
      have hdiv_sel : 2 ^ selectedStage hl L i ∣ Quenched.dim (L.N i) := hpr.2.1.choose
      have hq_eq : selectedQ0 hl c L i =
          reindexDim (Quenched.dimension (L.N i)) (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
        unfold selectedQ0; rw [dif_pos hpr]
      have hm_eq : coarseMoment (by simpa [Quenched.dimension] using hdiv_sel) (selectedQ0 hl c L i) =
          coarseMoment hdiv_sel (calRef hdiv_sel (recRef lam (slot L.cfrozen.toFrozen i))) := by
        funext αs; rw [hq_eq]
        have hre : ∀ {D₁ D₂ : ℕ} (h1 : D₁ = D₂) (ha : 2 ^ selectedStage hl L i ∣ D₁)
            (hb : 2 ^ selectedStage hl L i ∣ D₂) (Q : CMatrix (Fin D₁) (Fin D₁)),
            coarseMoment hb (reindexDim h1 Q) αs = coarseMoment ha Q αs := by
          intro _ _ h1 _ _ _; subst h1; rfl
        exact hre (Quenched.dimension (L.N i)) hdiv_sel _ _
      rw [hm_eq]; unfold selectedEpsilonTotal; dsimp only; rw [dif_pos hdiv_sel]
      exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hmq : (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl (effJ0_pos hl c L i)) ^ 2 ≤
        selectedEpsilonTotal hl L i := by
      have hgen : ∀ {a b : ℕ} (hab : a = b) (ha0 : 0 < a) (hb0 : 0 < b),
          (b : ℝ) * (coarseMeshDiam hl hb0) ^ 2 ≤ selectedEpsilonTotal hl L i →
          (a : ℝ) * (coarseMeshDiam hl ha0) ^ 2 ≤ selectedEpsilonTotal hl L i := by
        intro _ _ hab _ _ h'; subst hab; exact h'
      refine hgen heff.2.1 (effJ0_pos hl c L i) (Nat.two_pow_pos _) ?_
      unfold selectedEpsilonTotal; dsimp only
      exact (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨(coarseBlockCalibrated_cumulant1_and_2 (Nat.two_pow_pos _) (effJ0_pos hl c L i) _ hcal).1,
      hdisc_sel, hdisc_sel.trans hε1, hmq⟩
  -- Prove `∫ ω in G_i, pinchConnectedRateC ω ∂μ i - pinchQuadNum / pinchQuadDen → 0`.
  have hmid : Tendsto (fun i =>
      (∫ ω in pinchGoodEvent (c := c) hl L hs hSeq i,
        pinchConnectedRateC hl L p i (g i ω.1) (ξ_coeff i) ω ∂μ i) -
      pinchQuadNum hl (effJ0_pos hl c L i) p / pinchQuadDen hl (effJ0_pos hl c L i) p)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let C_eps : ℝ := M₄ * (1 / m + A * Lm / m ^ 2) + 1
    have hCeps_pos : 0 < C_eps := by
      dsimp only [C_eps]
      linarith only [mul_nonneg hM₄_nn (add_nonneg (div_nonneg zero_le_one hm.le)
        (div_nonneg (mul_nonneg hA hLm) (sq_nonneg m)))]
    let ε : ℝ := η / (2 * C_eps)
    have hε_pos : 0 < ε := div_pos hη (mul_pos zero_lt_two hCeps_pos)
    obtain ⟨δ, hδ_pos, huc_th, huc_g⟩ := huc ε hε_pos
    let M_tot0 : ℝ := M_p + C_p * 2
    have hMt0_nn : 0 ≤ M_tot0 := add_nonneg (by linarith only [hMp1]) (mul_nonneg hCp_pos.le zero_le_two)
    let detErr (i : ℕ) : ℝ :=
      B_F * (15 * K_e ^ 3 * (4 * C_dress * t_seq i) * M_tot0 +
        32 * (A_star * t_seq i + G_star * t_seq i ^ 2) * M_tot0 +
        C_p * (2 * selectedEpsilonTotal hl L i)) +
      B_F * M₄ * (((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) / ((2 ^ L.N i : ℕ) : ℝ) +
        3 * (effJ hl c L i : ℝ)⁻¹)
    let C_ρ : ℝ := M₄ * (1 / m * (6 * (A * Lm) / δ) + (A * Lm) / m ^ 2 * (2 * M_th / δ))
    have hCρ_nn : 0 ≤ C_ρ := mul_nonneg hM₄_nn (add_nonneg
      (mul_nonneg (div_nonneg zero_le_one hm.le) (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hA hLm)) hδ_pos.le))
      (mul_nonneg (div_nonneg (mul_nonneg hA hLm) (sq_nonneg m)) (div_nonneg (mul_nonneg zero_le_two hMth) hδ_pos.le)))
    let r_bad : ℝ := chartFixedRadius A_star G_star
    let C_bad : ℝ := B_F * (15 * K_e ^ 3 * (4 * C_dress * r_bad) * M_tot0 +
      32 * (A_star * r_bad + G_star * r_bad ^ 2) * M_tot0 + C_p * 2) + B_F * M₄ * 4 + 2 * B_F * M₄
    have hCbad_nn : 0 ≤ C_bad := by
      have hr_nn : 0 ≤ r_bad := (chartFixedRadius_pos A_star G_star).le
      exact add_nonneg (add_nonneg (mul_nonneg hBF_nn (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hKe_nn 3))
          (mul_nonneg (mul_nonneg (by norm_num) hCd_pos.le) hr_nn)) hMt0_nn)
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hA_nn hr_nn) (mul_nonneg hG_nn (sq_nonneg _)))) hMt0_nn))
        (mul_nonneg hCp_pos.le zero_le_two))) (mul_nonneg (mul_nonneg hBF_nn hM₄_nn) (by norm_num)))
        (mul_nonneg (mul_nonneg zero_le_two hBF_nn) hM₄_nn)
    have hdet_zero : Tendsto detErr atTop (𝓝 0) := by
      have h1 : Tendsto (fun i => 15 * K_e ^ 3 * (4 * C_dress * t_seq i) * M_tot0) atTop (𝓝 0) := by
        simpa using ((ht_zero.const_mul (4 * C_dress)).const_mul (15 * K_e ^ 3)).mul_const M_tot0
      have h2 : Tendsto (fun i => 32 * (A_star * t_seq i + G_star * t_seq i ^ 2) * M_tot0) atTop (𝓝 0) := by
        simpa using (((ht_zero.const_mul A_star).add ((ht_zero.pow 2).const_mul G_star)).const_mul 32).mul_const M_tot0
      have h3 : Tendsto (fun i => C_p * (2 * selectedEpsilonTotal hl L i)) atTop (𝓝 0) := by
        simpa using (hε_zero.const_mul 2).const_mul C_p
      have h4 : Tendsto (fun i => B_F * M₄ *
          (((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) / ((2 ^ L.N i : ℕ) : ℝ) +
            3 * (effJ hl c L i : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa using (hKD_zero.add (hJ_inv_zero.const_mul 3)).const_mul (B_F * M₄)
      simpa [detErr, Nat.cast_pow, Nat.cast_ofNat] using (((h1.add h2).add h3).const_mul B_F).add h4
    have htot_zero : Tendsto (fun i =>
        detErr i + C_ρ * (r_X i +
          interchangeExpect (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
            (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)) (permL1Disp hl) +
          coarseMeshDiam hl (effJ0_pos hl c L i)) +
        C_bad * (WallInverse.law lam (2 ^ L.N i) (bad hl (2 ^ L.N i))).toReal +
        B_F * M₄ * (μ i (pinchGoodEvent (c := c) hl L hs hSeq i)ᶜ).toReal) atTop (𝓝 0) := by
      have hr := ((hrX_zero.add hdisp_lim).add hmesh_zero).const_mul C_ρ
      have hb := hbad_zero.const_mul C_bad
      have hc := hsup0.const_mul (B_F * M₄)
      simpa using ((hdet_zero.add hr).add hb).add hc
    have hraw_ch : bohrRawRadius lam ≤ chamber lam := (band_inside hl).le.trans (chamber_large hl).le
    obtain ⟨I, hI⟩ := ((htot_zero.eventually (gt_mem_nhds (half_pos hη))).and
      ((hε_zero.eventually (Iic_mem_nhds zero_lt_one)).and
      (href_ev.and (ht_bd.and (hg_ch.and (hg_close.and
        ((hKD_zero.eventually (Iic_mem_nhds zero_lt_one)).and
         ((hJ_inv_zero.eventually (Iic_mem_nhds zero_lt_one)).and
          (hD_top.eventually (eventually_ge_atTop 2)))))))))) |>.exists_forall_of_atTop
    refine ⟨I, fun i hi => ?_⟩
    obtain ⟨htot_lt, hε_le1, ⟨hm1, hdisc_sel, hdisc1, hmq⟩, hti, hchi, hcli, hKD1, hJi1, hD2⟩ := hI i hi
    have hDnat : 0 < 2 ^ L.N i := Nat.two_pow_pos _
    have hDpos : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := Nat.cast_pos.mpr hDnat
    have hd1 : 1 ≤ L.N i := by
      by_contra h0; have : L.N i = 0 := by omega
      rw [this] at hD2; norm_num at hD2
    haveI : IsProbabilityMeasure (μ i) := effFactoryMeasure_isProbability hl c L hd1
    haveI : IsProbabilityMeasure (WallInverse.law lam (2 ^ L.N i)) := WallInverse.probability hl hD2
    let hJ₀ := effJ0_pos hl c L i
    let hJ := effJ_pos hl c L i
    let hJ₀D := effJ0_dvd hl c L i
    let hJD := effJ_dvd hl c L i
    let G := pinchGoodEvent (c := c) hl L hs hSeq i
    let Qv : ℝ := pinchQuadNum hl hJ₀ p / pinchQuadDen hl hJ₀ p
    let fC : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) → ℝ :=
      fun ω => pinchConnectedRateC hl L p i (g i ω.1) (ξ_coeff i) ω
    have hGm : MeasurableSet G := pinchGoodEvent_measurableSet hl L hs hSeq i
    have hfC_m : Measurable fC :=
      pinchConnectedRateC_measurable hl L p h₁.continuous.measurable h₂.continuous.measurable i (hg_meas i) (hξ_meas i)
    have hQv_bd : |Qv| ≤ B_F * M₄ := by
      dsimp only [Qv]
      have hden_ge : m ≤ pinchQuadDen hl hJ₀ p := by
        unfold pinchQuadDen
        have hsum : (effJ0 hl c L i : ℝ) * m ≤ ∑ a : Fin (effJ0 hl c L i), thermal p lam (coarseCentroid hl hJ₀ a) := by
          calc (effJ0 hl c L i : ℝ) * m = ∑ _a : Fin (effJ0 hl c L i), m := by simp
            _ ≤ _ := Finset.sum_le_sum fun a _ => (hth _ ((abs_le.mpr (coarseCentroid_mem hl hJ₀ a)).trans hraw_ch)).1
        have hJ₀p : (0 : ℝ) < (effJ0 hl c L i : ℝ) := Nat.cast_pos.mpr hJ₀
        calc m = (effJ0 hl c L i : ℝ)⁻¹ * ((effJ0 hl c L i : ℝ) * m) := by field_simp [hJ₀p.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hJ₀p.le)
      have hnum_le : |pinchQuadNum hl hJ₀ p| ≤ A * Lm * M₄ := by
        unfold pinchQuadNum
        have hJ₀p : (0 : ℝ) < (effJ0 hl c L i : ℝ) := Nat.cast_pos.mpr hJ₀
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hJ₀p.le 3))]
        have hpt : ∀ a b e : Fin (effJ0 hl c L i),
            |(incoming p lam (coarseCentroid hl hJ₀ b) (coarseCentroid hl hJ₀ a) *
              outgoing p lam (coarseCentroid hl hJ₀ b) (coarseCentroid hl hJ₀ e)) *
              nativeQCumulantDensity hl ![coarseCentroid hl hJ₀ a, coarseCentroid hl hJ₀ b,
                coarseCentroid hl hJ₀ e, coarseCentroid hl hJ₀ b]| ≤ A * Lm * M₄ := fun a b e => by
          rw [abs_mul, abs_mul]
          refine mul_le_mul (mul_le_mul
            (hw _ ((abs_le.mpr (coarseCentroid_mem hl hJ₀ a)).trans hraw_ch) _ ((abs_le.mpr (coarseCentroid_mem hl hJ₀ b)).trans hraw_ch)).1
            (hw _ ((abs_le.mpr (coarseCentroid_mem hl hJ₀ e)).trans hraw_ch) _ ((abs_le.mpr (coarseCentroid_mem hl hJ₀ b)).trans hraw_ch)).2
            (abs_nonneg _) hA)
            (nativeQCumulantDensity_abs_le hl fun r => by fin_cases r <;> exact coarseCentroid_mem hl hJ₀ _)
            (abs_nonneg _) (mul_nonneg hA hLm)
        calc ((effJ0 hl c L i : ℝ) ^ 3)⁻¹ * |∑ a, ∑ b, ∑ e, _|
            ≤ ((effJ0 hl c L i : ℝ) ^ 3)⁻¹ * ∑ _a : Fin (effJ0 hl c L i), ∑ _b : Fin (effJ0 hl c L i), ∑ _e : Fin (effJ0 hl c L i), A * Lm * M₄ :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun b _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun e _ => hpt a b e)
                (inv_nonneg.mpr (pow_nonneg hJ₀p.le 3))
          _ = A * Lm * M₄ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJ₀p.ne']
      rw [abs_div, abs_of_pos (hm.trans_le hden_ge)]
      exact div_le_div₀ (mul_nonneg (mul_nonneg hA hLm) hM₄_nn) hnum_le hm hden_ge |>.trans_eq (by dsimp [B_F]; ring)
    have hεc_le : coarseArrayDiscrepancy (effJ0 hl c L i) (coarseMoment hJ₀D (effQ0 hl c L i)) (nativeCoarseMoment hl hJ₀) +
        (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2 ≤ 2 * selectedEpsilonTotal hl L i := by
      linarith only [hdisc_sel, hmq]
    have hεc_le2 : coarseArrayDiscrepancy (effJ0 hl c L i) (coarseMoment hJ₀D (effQ0 hl c L i)) (nativeCoarseMoment hl hJ₀) +
        (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2 ≤ 2 := by
      linarith only [hεc_le, hε_le1]
    have hpt_bd : ∀ ω ∈ G, (∀ k, |g i ω.1 k| ≤ chamber lam) →
        (ω.1 ∉ bad hl (2 ^ L.N i) →
          (((2 ^ L.N i : ℕ) : ℝ)⁻¹) * ∑ k : Fin (2 ^ L.N i), |g i ω.1 k - classicalLocation hl k| ≤ r_X i) →
        |fC ω - Qv| ≤ detErr i + C_ρ * (r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀) +
          (C_eps - 1) * ε + (bad hl (2 ^ L.N i)).indicator (fun _ => C_bad) ω.1 := by
      intro ω hωG hωch hωcl
      let sl := jointSlot (2 ^ L.N i) (effJ0 hl c L i) (effJ hl c L i) hJ₀ hJ ω.2.2
      let D : ℝ := ((2 ^ L.N i : ℕ) : ℝ)
      let p_emp : Fin (effJ0 hl c L i) × Fin (effJ hl c L i) → ℝ := fun u => Joint.size (FibreOf sl u) / D
      let F_w := chartTriple (g i ω.1) p (rankEquiv sl) lam
      let m_i := coarseMoment hJ₀D (effQ0 hl c L i)
      have hmarg : ∀ a : Fin (effJ0 hl c L i), ∑ b : Fin (effJ hl c L i), Joint.size (FibreOf sl (a, b)) / D = (effJ0 hl c L i : ℝ)⁻¹ :=
        empProb_old_marginal hDnat hJ₀ hJ hJ₀D hJD ω.2.2
      have hden_ge : m ≤ WallInverse.sample (g i ω.1) (thermal p lam) := sample_cap hDnat hωch (fun x hx => (hth x hx).1)
      have hden_pos : 0 < WallInverse.sample (g i ω.1) (thermal p lam) := hm.trans_le hden_ge
      have hwm_bd : ∀ v u w, |Joint.weightMean F_w v u w| ≤ B_F := by
        intro v u w
        unfold Joint.weightMean
        by_cases h0 : Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) * Joint.size (FibreOf sl w) = 0
        · rw [h0, div_zero, abs_zero]; exact hBF_nn
        · have hpos : 0 < Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) * Joint.size (FibreOf sl w) :=
            lt_of_le_of_ne (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Ne.symm h0)
          rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
          calc |∑ j, ∑ a, ∑ k, F_w v j u w a k|
              ≤ ∑ _j : FibreOf sl v, ∑ _a : FibreOf sl u, ∑ _k : FibreOf sl w, B_F :=
                (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ =>
                    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => by
                      dsimp only [F_w]; rw [triple_weight, abs_mul, abs_mul, abs_inv, abs_of_pos hden_pos, ← div_eq_mul_inv]
                      exact div_le_div₀ (mul_nonneg hA hLm) (mul_le_mul (hw _ (hωch _) _ (hωch _)).1
                        (hw _ (hωch _) _ (hωch _)).2 (abs_nonneg _) hA) hm hden_ge
            _ = B_F * (Joint.size (FibreOf sl u) * Joint.size (FibreOf sl v) * Joint.size (FibreOf sl w)) := by
                unfold Joint.size; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hdress_t : ∀ (a b e f' : Fin (effJ0 hl c L i) × Fin (effJ hl c L i)),
          ‖cellDressedTensor hl hJ (ξ_coeff i ω.1) a b e f'‖ ≤ C_dress * t_seq i :=
        fun a b e f' => ((hdress_r1 (effJ_pos hl c L i) (ξ_coeff i ω.1)).norm_le ![a, b, e, f']).trans
          (mul_le_mul_of_nonneg_left (hti ω.1) hCd_pos.le)
      have hb1 := pinchConnectedGamma_sub_linearCent_le hl hCp_pos hMp1 hd1 hJ₀ hJ
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i) (effMeanCount hl c L i) (effQ0 hl c L i)
        hA_nn hG_nn hCd_pos.le (ht_nn i) (ht_rad i) hBF_nn ω.2.2 ω.2.1 hωG.2.1
        (hξ_hc i ω.1) (hti ω.1) hdress_t m_i
        (fun b₁ b₂ b₃ b₄ => hpinch_bd hJ₀ hJ hDpos hmarg m_i hm1 hdisc1 b₁ b₂ b₃ b₄) F_w hwm_bd
      have hb2 := pinchLinearCentGamma_sub_rankRatio_le hl hDnat hJ₀ hJ hJ₀D hJD ω.2.2 p hA hLm hm hM₄_nn
        (fun x hx => (hth x hx).1) hw (fun xs hxs => nativeQCumulantDensity_abs_le hl hxs) (g i ω.1) hωch
      have hMt_le : M_p + C_p * (coarseArrayDiscrepancy (effJ0 hl c L i) m_i (nativeCoarseMoment hl hJ₀) +
          (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2) ≤ M_tot0 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hεc_le2 hCp_pos.le)
      have hb12 : |fC ω - pinchRankNum hl hJ₀ p (g i ω.1) (fun k => (sl k).1) /
          WallInverse.sample (g i ω.1) (thermal p lam)| ≤ detErr i := by
        let ε_ci := coarseArrayDiscrepancy (effJ0 hl c L i) m_i (nativeCoarseMoment hl hJ₀) +
          (effJ0 hl c L i : ℝ) * (coarseMeshDiam hl hJ₀) ^ 2
        have h1 : B_F * (15 * K_e ^ 3 * (4 * C_dress * t_seq i) * (M_p + C_p * ε_ci) +
            32 * (A_star * t_seq i + G_star * t_seq i ^ 2) * (M_p + C_p * ε_ci) + C_p * ε_ci) ≤
            B_F * (15 * K_e ^ 3 * (4 * C_dress * t_seq i) * M_tot0 +
            32 * (A_star * t_seq i + G_star * t_seq i ^ 2) * M_tot0 +
            C_p * (2 * selectedEpsilonTotal hl L i)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_)
            (mul_le_mul_of_nonneg_left hεc_le hCp_pos.le)) hBF_nn
          · exact mul_le_mul_of_nonneg_left hMt_le (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hKe_nn 3))
              (mul_nonneg (mul_nonneg (by norm_num) hCd_pos.le) (ht_nn i)))
          · exact mul_le_mul_of_nonneg_left hMt_le (mul_nonneg (by norm_num)
              (add_nonneg (mul_nonneg hA_nn (ht_nn i)) (mul_nonneg hG_nn (sq_nonneg _))))
        exact (abs_sub_le _ _ _).trans (add_le_add (hb1.trans h1) hb2)
      have hrank_bd : |pinchRankNum hl hJ₀ p (g i ω.1) (fun k => (sl k).1) /
          WallInverse.sample (g i ω.1) (thermal p lam)| ≤ B_F * M₄ := by
        rw [abs_div, abs_of_pos hden_pos]
        refine (div_le_div₀ (mul_nonneg (mul_nonneg hA hLm) hM₄_nn) ?_ hm hden_ge).trans_eq (by dsimp [B_F]; ring)
        unfold pinchRankNum
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hDpos.le 3))]
        calc (D ^ 3)⁻¹ * |∑ a, ∑ b, ∑ e, _|
            ≤ (D ^ 3)⁻¹ * ∑ _a : Fin (2 ^ L.N i), ∑ _b : Fin (2 ^ L.N i), ∑ _e : Fin (2 ^ L.N i), A * Lm * M₄ :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun b _ =>
                  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun e _ => by
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul (mul_le_mul (hw _ (hωch _) _ (hωch _)).1 (hw _ (hωch _) _ (hωch _)).2 (abs_nonneg _) hA)
                      (nativeQCumulantDensity_abs_le hl fun r => by fin_cases r <;> exact coarseCentroid_mem hl hJ₀ _)
                      (abs_nonneg _) (mul_nonneg hA hLm)) (inv_nonneg.mpr (pow_nonneg hDpos.le 3))
          _ = A * Lm * M₄ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [D]; field_simp [hDpos.ne']
      by_cases hbad_w : ω.1 ∈ bad hl (2 ^ L.N i)
      · rw [Set.indicator_of_mem hbad_w]
        have hdet_le_bad : detErr i ≤ C_bad - 2 * B_F * M₄ := by
          dsimp only [detErr, C_bad]
          have h1 : t_seq i ≤ r_bad := ht_rad i
          have h2 : t_seq i ^ 2 ≤ r_bad ^ 2 := pow_le_pow_left₀ (ht_nn i) h1 2
          have h3 : 2 * selectedEpsilonTotal hl L i ≤ 2 := by linarith only [hε_le1]
          have h4 : ((effJ0 hl c L i : ℝ) * (effJ hl c L i : ℝ)) / D + 3 * (effJ hl c L i : ℝ)⁻¹ ≤ 4 := by
            linarith only [hKD1, hJi1]
          have h12 : 15 * K_e ^ 3 * (4 * C_dress * t_seq i) * M_tot0 ≤ 15 * K_e ^ 3 * (4 * C_dress * r_bad) * M_tot0 := by
            refine mul_le_mul_of_nonneg_right ?_ hMt0_nn
            rw [show 15 * K_e ^ 3 * (4 * C_dress * t_seq i) = 60 * K_e ^ 3 * C_dress * t_seq i by ring,
              show 15 * K_e ^ 3 * (4 * C_dress * r_bad) = 60 * K_e ^ 3 * C_dress * r_bad by ring]
            exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hKe_nn 3)) hCd_pos.le)
          have h22 : 32 * (A_star * t_seq i + G_star * t_seq i ^ 2) * M_tot0 ≤ 32 * (A_star * r_bad + G_star * r_bad ^ 2) * M_tot0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hA_nn)
              (mul_le_mul_of_nonneg_left h2 hG_nn)) (by norm_num)) hMt0_nn
          have h32 : C_p * (2 * selectedEpsilonTotal hl L i) ≤ C_p * 2 := mul_le_mul_of_nonneg_left h3 hCp_pos.le
          have h42 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hBF_nn hM₄_nn)
          have h52 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h12 h22) h32) hBF_nn
          linarith only [h42, h52]
        have hρ_nn : 0 ≤ r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀ :=
          add_nonneg (add_nonneg (hrX_nn i) (permL1Disp_nonneg hl ω.2.2)) (coarseMeshDiam_nonneg hl hJ₀)
        have hdet_nn : 0 ≤ detErr i := (abs_nonneg _).trans hb12
        have hce : 0 ≤ (C_eps - 1) * ε := by
          dsimp only [C_eps]
          exact mul_nonneg (by linarith only [mul_nonneg hM₄_nn (add_nonneg (div_nonneg zero_le_one hm.le)
            (div_nonneg (mul_nonneg hA hLm) (sq_nonneg m)))]) hε_pos.le
        have htri := abs_sub_le (fC ω) (pinchRankNum hl hJ₀ p (g i ω.1) (fun k => (sl k).1) /
          WallInverse.sample (g i ω.1) (thermal p lam)) Qv
        have h2 := abs_sub (pinchRankNum hl hJ₀ p (g i ω.1) (fun k => (sl k).1) /
          WallInverse.sample (g i ω.1) (thermal p lam)) Qv
        linarith only [htri, hb12, h2, hrank_bd, hQv_bd, hdet_le_bad, mul_nonneg hCρ_nn hρ_nn, hce, hdet_nn]
      · rw [Set.indicator_of_notMem hbad_w, add_zero]
        have hb3 := pinchRankRatio_sub_quadRatio_le hl hA hLm hm hMth hM₄_nn hε_pos hδ_pos
          hth hw (fun xs hxs => nativeQCumulantDensity_abs_le hl hxs) huc_th huc_g
          hDnat hJ₀ hJ hJ₀D hJD (g i ω.1) hωch ω.2.2 (hrX_nn i) (hωcl hbad_w)
        have hrew : M₄ * (1 / m * (ε + 6 * (A * Lm) / δ * (r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀)) +
            A * Lm / m ^ 2 * (ε + 2 * M_th / δ * (r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀))) =
            C_ρ * (r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀) + (C_eps - 1) * ε := by
          dsimp only [C_ρ, C_eps]; ring
        have htri := abs_sub_le (fC ω) (pinchRankNum hl hJ₀ p (g i ω.1) (fun k => (sl k).1) /
          WallInverse.sample (g i ω.1) (thermal p lam)) Qv
        linarith only [htri, hb12, hb3, hrew]
    have hraw : MeasurePreserving (factoryRaw (D := 2 ^ L.N i) (J₀ := effJ0 hl c L i))
        (μ i) (WallInverse.law lam (2 ^ L.N i)) :=
      factoryRaw_measurePreserving lam (physicalInterchangeRate_nonneg _ _) _
    have hch_ae : ∀ᵐ ω ∂μ i, ∀ k, |g i ω.1 k| ≤ chamber lam := hraw.quasiMeasurePreserving.ae hchi
    have hcl_ae : ∀ᵐ ω ∂μ i, ω.1 ∉ bad hl (2 ^ L.N i) →
        (((2 ^ L.N i : ℕ) : ℝ)⁻¹) * ∑ k : Fin (2 ^ L.N i), |g i ω.1 k - classicalLocation hl k| ≤ r_X i :=
      hraw.quasiMeasurePreserving.ae hcli
    have hperm_m : Measurable (fun ω : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) => permL1Disp hl ω.2.2) :=
      (show Measurable (permL1Disp (D := 2 ^ L.N i) hl) from fun _ _ => MeasurableSet.of_discrete).comp
        (measurable_snd.comp measurable_snd)
    have hperm_bd : ∀ ω : FactorySpace (2 ^ L.N i) (effJ0 hl c L i), ‖permL1Disp hl ω.2.2‖ ≤ 2 * bohrRawRadius lam := by
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (permL1Disp_nonneg hl ω.2.2)]
      unfold permL1Disp
      calc ((2 ^ L.N i : ℕ) : ℝ)⁻¹ * ∑ k : Fin (2 ^ L.N i), |classicalLocation hl k - classicalLocation hl (ω.2.2.symm k)|
          ≤ ((2 ^ L.N i : ℕ) : ℝ)⁻¹ * ∑ _k : Fin (2 ^ L.N i), 2 * bohrRawRadius lam :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => by
              linarith only [abs_sub (classicalLocation hl k) (classicalLocation hl (ω.2.2.symm k)),
                (raw_locations hl k).1, (raw_locations hl (ω.2.2.symm k)).1]) (inv_nonneg.mpr hDpos.le)
        _ = 2 * bohrRawRadius lam := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hDpos.ne']
    have hperm_int : Integrable (fun ω : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) => permL1Disp hl ω.2.2) (μ i) :=
      Integrable.of_bound hperm_m.aestronglyMeasurable _ (Eventually.of_forall hperm_bd)
    have hbad_ind_m : Measurable (fun ω : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) =>
        (bad hl (2 ^ L.N i)).indicator (fun _ => C_bad) ω.1) :=
      (measurable_const.indicator (measurable_bad hl)).comp measurable_fst
    have hbad_ind_int : Integrable (fun ω : FactorySpace (2 ^ L.N i) (effJ0 hl c L i) =>
        (bad hl (2 ^ L.N i)).indicator (fun _ => C_bad) ω.1) (μ i) :=
      Integrable.of_bound hbad_ind_m.aestronglyMeasurable C_bad (Eventually.of_forall fun ω => by
        by_cases h : ω.1 ∈ bad hl (2 ^ L.N i)
        · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg hCbad_nn]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact hCbad_nn)
    let maj (ω : FactorySpace (2 ^ L.N i) (effJ0 hl c L i)) : ℝ :=
      detErr i + C_ρ * (r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀) +
        (C_eps - 1) * ε + (bad hl (2 ^ L.N i)).indicator (fun _ => C_bad) ω.1
    have hmaj_int : Integrable maj (μ i) := by
      dsimp only [maj]
      exact (((integrable_const _).add (((integrable_const _).add hperm_int).add (integrable_const _) |>.const_mul C_ρ)).add
        (integrable_const _)).add hbad_ind_int
    have hmaj_nn : ∀ ω, 0 ≤ maj ω := by
      intro ω
      dsimp only [maj]
      have hdet_nn : 0 ≤ detErr i := add_nonneg (mul_nonneg hBF_nn (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hKe_nn 3))
          (mul_nonneg (mul_nonneg (by norm_num) hCd_pos.le) (ht_nn i))) hMt0_nn)
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hA_nn (ht_nn i)) (mul_nonneg hG_nn (sq_nonneg _)))) hMt0_nn))
        (mul_nonneg hCp_pos.le (mul_nonneg zero_le_two (selectedEpsilonTotal_pos hl L i).le))))
        (mul_nonneg (mul_nonneg hBF_nn hM₄_nn) (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hDpos.le)
          (mul_nonneg (by norm_num) (inv_nonneg.mpr (Nat.cast_nonneg _)))))
      have hρ_nn : 0 ≤ r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀ :=
        add_nonneg (add_nonneg (hrX_nn i) (permL1Disp_nonneg hl ω.2.2)) (coarseMeshDiam_nonneg hl hJ₀)
      have hce : 0 ≤ (C_eps - 1) * ε := by
        dsimp only [C_eps]
        exact mul_nonneg (by linarith only [mul_nonneg hM₄_nn (add_nonneg (div_nonneg zero_le_one hm.le)
          (div_nonneg (mul_nonneg hA hLm) (sq_nonneg m)))]) hε_pos.le
      exact add_nonneg (add_nonneg (add_nonneg hdet_nn (mul_nonneg hCρ_nn hρ_nn)) hce)
        (Set.indicator_nonneg (fun _ _ => hCbad_nn) _)
    have hdiff_ae : ∀ᵐ ω ∂(μ i).restrict G, ‖fC ω - Qv‖ ≤ maj ω := by
      filter_upwards [ae_restrict_mem hGm, ae_restrict_of_ae hch_ae, ae_restrict_of_ae hcl_ae] with ω h1 h2 h3
      exact hpt_bd ω h1 h2 h3
    have hdiff_int : Integrable (fun ω => fC ω - Qv) ((μ i).restrict G) :=
      hmaj_int.integrableOn.mono' (hfC_m.sub measurable_const).aestronglyMeasurable hdiff_ae
    have hfC_int : Integrable fC ((μ i).restrict G) :=
      (hdiff_int.add (integrable_const Qv)).congr (Eventually.of_forall fun ω => by simp [Pi.add_apply])
    have hsplit : (∫ ω in G, fC ω ∂μ i) - Qv =
        (∫ ω in G, (fC ω - Qv) ∂μ i) - Qv * (μ i Gᶜ).toReal := by
      rw [integral_sub hfC_int (integrable_const Qv), setIntegral_const, smul_eq_mul, Measure.real_def]
      have hsum_p : (μ i G).toReal + (μ i Gᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          measure_add_measure_compl hGm, measure_univ, ENNReal.toReal_one]
      have hcm : 1 - (μ i G).toReal = (μ i Gᶜ).toReal := by linarith only [hsum_p]
      rw [show (∫ ω in G, fC ω ∂μ i) - (μ i G).toReal * Qv - Qv * (μ i Gᶜ).toReal =
          (∫ ω in G, fC ω ∂μ i) - Qv * ((μ i G).toReal + (μ i Gᶜ).toReal) by ring, hsum_p, mul_one]
    have hmaj_eval : (∫ ω, maj ω ∂μ i) =
        detErr i + C_ρ * (r_X i +
          interchangeExpect (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
            (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)) (permL1Disp hl) +
          coarseMeshDiam hl hJ₀) +
        (C_eps - 1) * ε + C_bad * (WallInverse.law lam (2 ^ L.N i) (bad hl (2 ^ L.N i))).toReal := by
      dsimp only [maj]
      have hperm_c : Integrable (fun ω => r_X i + permL1Disp hl ω.2.2) (μ i) :=
        (integrable_const _).add hperm_int
      have hperm_c2 : Integrable (fun ω => r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀) (μ i) :=
        hperm_c.add (integrable_const _)
      have hperm_sc : Integrable (fun ω => C_ρ * (r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀)) (μ i) :=
        hperm_c2.const_mul C_ρ
      have h1i : Integrable (fun ω => detErr i + C_ρ * (r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀)) (μ i) :=
        (integrable_const _).add hperm_sc
      have h2i : Integrable (fun ω => detErr i + C_ρ * (r_X i + permL1Disp hl ω.2.2 + coarseMeshDiam hl hJ₀) + (C_eps - 1) * ε) (μ i) :=
        h1i.add (integrable_const _)
      rw [integral_add h2i hbad_ind_int, integral_add h1i (integrable_const _),
        integral_add (integrable_const _) hperm_sc, integral_const_mul,
        integral_add hperm_c (integrable_const _),
        integral_add (integrable_const _) hperm_int, integral_const, integral_const, integral_const, integral_const,
        probReal_univ, one_smul, one_smul, one_smul, one_smul]
      have hp_eq : (∫ ω, permL1Disp hl ω.2.2 ∂μ i) =
          interchangeExpect (physicalInterchangeRate (effTau hl c L i) (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)))
            (physicalSwapRates lam (effB hl c L i) (2 ^ L.N i)) (permL1Disp hl) :=
        integral_factoryMeasure_perm hl hD2 (physicalInterchangeRate_nonneg _ _) _ _
      have hb_eq : (∫ ω, (bad hl (2 ^ L.N i)).indicator (fun _ => C_bad) ω.1 ∂μ i) =
          C_bad * (WallInverse.law lam (2 ^ L.N i) (bad hl (2 ^ L.N i))).toReal := by
        change (∫ ω, (bad hl (2 ^ L.N i)).indicator (fun _ => C_bad) (factoryRaw ω) ∂μ i) = _
        rw [← integral_map hraw.measurable.aemeasurable
            ((measurable_const.indicator (measurable_bad hl)).aestronglyMeasurable),
          hraw.map_eq, integral_indicator (measurable_bad hl), setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      rw [hp_eq, hb_eq]
    have h1 : |∫ ω in G, (fC ω - Qv) ∂μ i| ≤ ∫ ω, maj ω ∂μ i :=
      (norm_integral_le_integral_norm _).trans ((integral_mono_ae hdiff_int.norm hmaj_int.integrableOn hdiff_ae).trans
        (setIntegral_le_integral hmaj_int (Eventually.of_forall hmaj_nn)))
    have h2 : |Qv * (μ i Gᶜ).toReal| ≤ B_F * M₄ * (μ i Gᶜ).toReal := by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right hQv_bd ENNReal.toReal_nonneg
    have h3 : (C_eps - 1) * ε ≤ η / 2 := by
      dsimp only [ε]
      have : (C_eps - 1) * (η / (2 * C_eps)) ≤ C_eps * (η / (2 * C_eps)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hη.le (mul_nonneg zero_le_two hCeps_pos.le))
      exact this.trans_eq (by field_simp [hCeps_pos.ne'])
    rw [Real.dist_eq, sub_zero, hsplit]
    rw [hmaj_eval] at h1
    linarith only [abs_sub (∫ ω in G, (fC ω - Qv) ∂μ i) (Qv * (μ i Gᶜ).toReal), h1, h2, h3, htot_lt]
  have hcomb := (hm4c1.add hmid).add hquad_lim
  rw [zero_add, zero_add] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun i => by dsimp only; rw [sub_add_sub_cancel, sub_add_cancel])

end GeneralTraceLimit

section SelectedWitnessReturn

/-- **M4C.2 Terminal Single-Witness Physical Root Return:**
unpacks `m4b4_selected_physical_root_return` **EXACTLY ONCE**, preserves the single tag-independent
witness `(ξ_b, v_star)` across all conclusions, proves `avgTrace → pinchNativeConst hl p` for all
smooth tags `p` (full smooth-tag scope, no support restriction), and exports both the unrestricted
constant-coefficient WIDTH return and the conditional posterior return gated strictly on
`0 < leadingOne hl p`. -/
theorem m4c2_selected_physical_root_return (bey : BeyTheorem24)
    (published : MeckesMeckesCor17) {lam b₀ c : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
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
    ∃ (ξ_b : ∀ i, HsHead s (hSeq i)) (v_star : ∀ i, AugHead s (hSeq i)),
      let ξ_total : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HsHead s (hSeq i) := fun i X =>
        ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)
      let ξ_coeff : ∀ i, (Fin (2 ^ L.N i) → ℝ) → HeadIdx4 (hSeq i) → ℂ :=
        fun i X => (ξ_total i X).toSub.val
      let μ := effFactoryMeasure hl c L
      let raw : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) → Fin (2 ^ L.N i) → ℝ :=
        fun _ => factoryRaw
      let slotFn : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
          Fin (2 ^ L.N i) → Fin (effJ0 hl c L i) × Fin (effJ hl c L i) :=
        fun i => factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i)
      let q0 : ∀ i, FactorySpace (2 ^ L.N i) (effJ0 hl c L i) →
          Matrix (Fin (2 ^ L.N i)) (Fin (2 ^ L.N i)) ℂ :=
        fun i => permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
          (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
          (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star (ξ_coeff i)
      (∀ i, Continuous (ξ_total i)) ∧
      (∀ i, Measurable (ξ_coeff i)) ∧
      (∀ i X, IsHermCyclic (hSeq i) (ξ_coeff i X)) ∧
      (∀ i X, hsNorm s (ξ_coeff i X) ≤ chartFixedRadius A_star G_star) ∧
      Tendsto (fun i => ‖ξ_b i‖) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ X : Fin (2 ^ L.N i) → ℝ,
        ‖ξ_total i X - ξ_b i‖ ≤ ((2 ^ L.N i : ℕ) : ℝ) ^ (-(7 / 8 : ℝ) + ε)) ∧
      (∃ M_ceil : ℝ, ∀ i ω, chartCore (slotFn i ω) (q0 i ω) (effJ hl c L i) M_ceil) ∧
      (∀ (p : Tags), 0 < p.Φ → 0 < p.Ω → ContDiff ℝ 2 p.χ₁ → ContDiff ℝ 2 p.χ₂ →
        Tendsto (fun i => avgTrace p (μ i) (wSpec (2 ^ L.N i)) lam (raw i) (slotFn i) (q0 i))
          atTop (𝓝 (pinchNativeConst hl p)) ∧
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
          (avgFirst hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
            leadingOne hl p)) atTop (𝓝 0) ∧
        Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
          (avgSecond hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
            leadingTwo hl p)) atTop (𝓝 (pinchNativeConst hl p)) ∧
        (0 < leadingOne hl p →
          (∀ᶠ i in atTop,
            0 < avgFirst hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i)) ∧
          Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ) *
            (avgSecond hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) /
              avgFirst hl h₀ p P (μ i) (wSpec (2 ^ L.N i)) (raw i) (slotFn i) (q0 i) -
              leadingTwo hl p / leadingOne hl p))
            atTop (𝓝 (pinchNativeConst hl p / leadingOne hl p)))) := by
  obtain ⟨ξ_b, v_star, hξ_cont, hξ_meas, hξ_hc, hξ_rad, hξb_lim, hdisp, _, _, _, hceil, hspec, hwidth⟩ :=
    m4b4_selected_physical_root_return bey published hl h₀ hc L w l nc hm hvol hg td
  let s := physicalHeadSobolev
  let hs : 2 ≤ s := by decide
  let r_s := chartFixedRadius (effAStar hl hs) (effGStar hl hs)
  have hD_top : Tendsto (fun i => (2 ^ L.N i : ℕ)) atTop atTop := by
    simpa [Quenched.dimension] using (Quenched.increasing L.size).tendsto_atTop
  have hDr_top : Tendsto (fun i => ((2 ^ L.N i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD_top
  let t_seq : ℕ → ℝ := fun i => min r_s (‖ξ_b i‖ + ((2 ^ L.N i : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)))
  have ht_nn : ∀ i, 0 ≤ t_seq i := fun i =>
    le_min (chartFixedRadius_pos _ _).le (add_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have ht_rad : ∀ i, t_seq i ≤ r_s := fun _ => min_le_left _ _
  have ht_bd : ∀ᶠ i in atTop, ∀ X : Fin (2 ^ L.N i) → ℝ, hsNorm s (ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)).toSub.val ≤ t_seq i := by
    filter_upwards [hdisp (1 / 8 : ℝ) (by norm_num)] with i hi X
    refine le_min (hξ_rad i X) ?_
    rw [← HsHead.norm_def]
    have htri := norm_add_le (ξ_b i) (((2 ^ L.N i : ℕ) : ℝ)⁻¹ • augEval (lam := lam) X (v_star i))
    have hdi := hi X
    simp only [add_sub_cancel_left] at hdi
    rw [show (-(7 / 8 : ℝ) + 1 / 8 : ℝ) = -(3 / 4 : ℝ) by norm_num] at hdi
    linarith only [htri, hdi]
  have ht_zero : Tendsto t_seq atTop (𝓝 0) :=
    squeeze_zero ht_nn (fun _ => min_le_right _ _)
      (by simpa [add_zero] using hξb_lim.add ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hDr_top))
  have he := coeff_growth hl h₀ (wp_meas h₀ w l hm hg)
    (add_nonneg (packing_pos h₀).le (by norm_num : (0 : ℝ) ≤ 3)) (wp_price h₀ w l hvol hg)
  have hv := drift_small hl he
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
          |torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i) X k - classicalLocation hl k| ≤ r_X i := by
    filter_upwards [hD_top.eventually (eventually_gt_atTop 0),
      hD_top.eventually ((grain_tends S).eventually_le_const zero_lt_one),
      hD_top.eventually hv] with i hd0 hg1 hvi
    refine (inside lam (2 ^ L.N i)).mono fun X hX hnb => ?_
    have hcl := shift_close hl hd0 hS hvi.2 hg1 hX
    have hgd := good_distance hl hd0 hnb
    have hDpos : (0 : ℝ) < ((2 ^ L.N i : ℕ) : ℝ) := Nat.cast_pos.mpr hd0
    calc ((2 ^ L.N i : ℕ) : ℝ)⁻¹ * ∑ k, |torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i) X k - classicalLocation hl k|
        ≤ ((2 ^ L.N i : ℕ) : ℝ)⁻¹ * ∑ _k : Fin (2 ^ L.N i), r_X i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
            (hcl k).trans ((mul_le_mul_of_nonneg_left hgd h2S).trans_eq (by dsimp [r_X]; ring))) (inv_nonneg.mpr hDpos.le)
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
    have hge : (4 * wall lam) ^ 2 * (WallInverse.law lam (2 ^ L.N i) (bad hl (2 ^ L.N i))).toReal ≤
        meanFee hl (2 ^ L.N i) := by
      haveI := WallInverse.probability hl hD2
      have hle : ∀ X, (bad hl (2 ^ L.N i)).indicator (fun _ => (4 * wall lam) ^ 2) X ≤ fee hl X := fun X =>
        le_add_of_nonneg_left (sq_nonneg _)
      have hint := integral_mono ((integrable_const _).indicator (measurable_bad hl)) (fee_int hl hD2) hle
      rwa [integral_indicator (measurable_bad hl), setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hint
    exact (le_div_iff₀' hw_pos).mpr hge
  refine ⟨ξ_b, v_star, hξ_cont, hξ_meas, hξ_hc, hξ_rad, hξb_lim, hdisp, hceil,
    fun p hΦ hΩ h₁ h₂ => ?_⟩
  have htr : Tendsto (fun i => avgTrace p (effFactoryMeasure hl c L i)
      (torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i)) lam factoryRaw
      (factorySlot (effJ0_pos hl c L i) (effJ_pos hl c L i))
      (permChartMatrix hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
        (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
        (effMeanCount hl c L i) (effQ0 hl c L i) s (ceilHead (2 ^ L.N i))
        (effAStar hl hs) (effGStar hl hs) (fun X => (ξ_b i + (((2 ^ L.N i : ℕ) : ℝ)⁻¹) • augEval (lam := lam) X (v_star i)).toSub.val)))
      atTop (𝓝 (pinchNativeConst hl p)) :=
    m4c2_avgTrace_tendsto_nativeConst published hl hc hs L _
      (fun i => torusSpectrum hl b₀ (wpProfile w l b₀) (2 ^ L.N i))
      (fun i => displaced_measurable hl b₀ (drift_measurable hl _ (2 ^ L.N i)))
      (hspec.mono fun i hi => hi.mono fun X hX => hX.2)
      r_X hrX_nn hrX_zero hg_close hbad_zero _ hξ_meas hξ_hc hξ_rad t_seq ht_nn ht_rad ht_bd ht_zero
      p hΦ hΩ h₁ h₂
  obtain ⟨hW1, hW2, _, hWpost⟩ := hwidth p hΦ hΩ h₁ h₂
  refine ⟨htr, hW1, ?_, fun hA0 => ?_⟩
  · simpa [s, sub_add_cancel, zero_add] using hW2.add htr
  · obtain ⟨hpos, hq⟩ := hWpost hA0
    exact ⟨hpos, by simpa [s, sub_add_cancel, zero_add] using hq.add (htr.div_const (leadingOne hl p))⟩

end SelectedWitnessReturn

end SixBirdsBH.Replica.Gravitational.WallChart

