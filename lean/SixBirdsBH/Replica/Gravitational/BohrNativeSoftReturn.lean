import SixBirdsBH.Replica.Gravitational.BohrWardModeBounds
import SixBirdsBH.Replica.Gravitational.BohrHardClipReturn
import SixBirdsBH.Replica.Gravitational.BohrSoftRecoveryReturn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The exact-centered scalar source supplies the compact-map premises
of the existing soft gap and deterministic recovery-clock argument. -/
noncomputable section
open Filter Matrix MeasureTheory Metric Set SixBirdsBH.Recovery SixBirdsQGGR
open SixBirdsBH.Replica.Scrambling
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Topology

namespace SixBirdsBH.Replica.Gravitational

private def rawNativeRadius (lam : ℝ) : ℝ :=
  bohrRawWallScale (canonicalHeatQ lam)*bohrRawWallFactor (canonicalHeatQ lam)

private def nativeAnnularModes {W : Type*} [MeasurableSpace W] {D : ℕ}
    (μ : Measure W) (raw : W → Fin D → ℝ) (lam : ℝ) (w : W) (m : ℕ) : ℝ :=
  (∑ i, bohrWardTraceMode lam m (raw w i)) -
    ∫ t, ∑ i, bohrWardTraceMode lam m (raw t i) ∂μ

private def nativeAnnularCorrection (D : ℕ) (lam b₀ : ℝ) (X : ℕ → ℝ) : ℝ → ℝ :=
  bohrLatentCorrection D (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) X
    (bohrWardMode lam)

def bohrNativeSoftEnergy {W : Type*} [MeasurableSpace W] {D : ℕ}
    (μ : Measure W) (raw : W → Fin D → ℝ) (lam b₀ Φ : ℝ) (w : W) : Fin D → ℝ :=
  softBohrEnergy (canonicalHeatQ lam) Φ (hardBohrLatentSpectrum μ raw (bohrRawRadius lam)
    (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam) w)

/-- The extension is an auxiliary differentiable function for the
existing finite theorem. It agrees with the actual series on a
neighborhood of the closed sampling wall. -/
private theorem native_annular_wall_extension {lam b₀ : ℝ} (h : 0 < lam) (hb₀ : 0 < b₀) :
    ∀ᶠ D : ℕ in atTop, ∃ S : ℝ, 0 ≤ S ∧ ∃ f : (ℕ → ℝ) → ℝ → ℝ,
      (∀ X, Differentiable ℝ (f X)) ∧
      ∀ X t, t ∈ Icc (-rawNativeRadius lam) (rawNativeRadius lam) →
        f X t = t+nativeAnnularCorrection D lam b₀ X t ∧ |f X t-t| ≤ S ∧
        1/2 ≤ deriv (f X) t := by
  obtain ⟨R,S₀,S₁,hR,hPrice⟩ := bohr_actual_annular_clipped_series_prices h hb₀
  let b := rawNativeRadius lam
  have hb : 0 < b := mul_pos
    (div_pos (by norm_num) (Real.sqrt_pos.2
      (sub_pos.2 (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)))))
    (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one _))
  have hbR : b < R := hR
  let cut : ContDiffBump (0 : ℝ) :=
    ⟨(2*b+R)/3, (b+2*R)/3, by linarith, by linarith⟩
  have hin : b < cut.rIn := by change b < (2*b+R)/3; linarith
  have hout : cut.rOut < R := by change (b+2*R)/3 < R; linarith
  have hcut : Differentiable ℝ cut := (cut.contDiff (n := 1)).differentiable (by simp)
  filter_upwards [eventually_gt_atTop (0 : ℕ), bohr_latent_scale_small S₁] with D hD hSmall
  let S := bohrLatentScale D*max S₀ 0
  let f (X : ℕ → ℝ) (t : ℝ) := t+cut t*nativeAnnularCorrection D lam b₀ X t
  have hscale : 0 ≤ bohrLatentScale D := by unfold bohrLatentScale; positivity
  have hf (X : ℕ → ℝ) : Differentiable ℝ (f X) := by
    intro t
    by_cases ht : t ∈ Ioo (-R) R
    · exact differentiableAt_id.add ((hcut t).mul (hPrice D hD X t ht).2.1)
    have htOut : cut.rOut < |t| := hout.trans_le (le_of_not_gt fun hh => ht (abs_lt.mp hh))
    have he : f X =ᶠ[𝓝 t] (fun y : ℝ => y) := by
      have hAbs : ContinuousAt (fun y : ℝ => |y|) t := continuous_abs.continuousAt
      filter_upwards [hAbs.eventually (Ioi_mem_nhds htOut)] with y hy
      have hzero : cut y = 0 := cut.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        exact (show cut.rOut < |y| from hy).le)
      simp [f, hzero]
    exact differentiableAt_id.congr_of_eventuallyEq he
  refine ⟨S, mul_nonneg hscale (le_max_right _ _), f, hf, ?_⟩
  intro X t ht
  have htR : t ∈ Ioo (-R) R := ⟨by linarith [ht.1], ht.2.trans_lt hbR⟩
  have htIn : t ∈ ball (0 : ℝ) cut.rIn := by
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact ((abs_le.mpr ht).trans_lt hin)
  have hEq : f X =ᶠ[𝓝 t] (fun y => y+nativeAnnularCorrection D lam b₀ X y) := by
    filter_upwards [cut.eventuallyEq_one_of_mem_ball htIn] with y hy
    simp [f, show cut y = 1 from hy]
  obtain ⟨hdisp, hdiff, hderiv⟩ := hPrice D hD X t htR
  have hSlope := (bohr_latent_positive_slope (nativeAnnularCorrection D lam b₀ X) t
    (bohrLatentScale D*S₀) (bohrLatentScale D*S₁) hdiff hdisp hderiv hSmall).2
  refine ⟨hEq.eq_of_nhds, ?_, hEq.deriv_eq.symm ▸ hSlope⟩
  rw [hEq.eq_of_nhds, add_sub_cancel_left]
  exact hdisp.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hscale)

private theorem native_raw_wall_ae {W : Type*} [MeasurableSpace W] {D : ℕ}
    (μ : Measure W) (raw : W → Fin D → ℝ) (hraw : Measurable raw) (lam : ℝ)
    (hRaw : Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential (canonicalHeatQ lam))
      (-rawNativeRadius lam) (rawNativeRadius lam)) :
    ∀ᵐ w ∂μ, raw w ∈ bohrOrderedSpectrum D (-rawNativeRadius lam) (rawNativeRadius lam) := by
  let wall := bohrOrderedSpectrum D (-rawNativeRadius lam) (rawNativeRadius lam)
  have hm : MeasurableSet wall := bohrOrderedSpectrum_measurable _ _ _
  change (raw ⁻¹' wall) ∈ ae μ
  rw [mem_ae_iff, ← preimage_compl, ← Measure.map_apply hraw hm.compl, hRaw,
    bohr_raw_spectrum_law_apply _ _ _ hm.compl]
  simp [wall]

set_option maxHeartbeats 1500000 in
/-- The literal soft spectrum is ordered almost surely. The same
scalar law gives one deterministic positive lower bound for all its
gaps on the original raw-spacing success event. -/
theorem bohr_native_soft_spectral_gap {W : Type*} [MeasurableSpace W]
    {lam b₀ Φ : ℝ} (h : 0 < lam) (hb₀ : 0 < b₀) (hΦ : 0 < Φ) :
    ∀ᶠ D : ℕ in atTop, ∀ (μ : Measure W) [IsProbabilityMeasure μ]
      (raw : W → Fin D → ℝ), Measurable raw →
      Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential (canonicalHeatQ lam))
        (-rawNativeRadius lam) (rawNativeRadius lam) →
      (∀ᵐ w ∂μ, StrictAnti (bohrNativeSoftEnergy μ raw lam b₀ Φ w)) ∧
      ∃ (gap : ℝ) (good : Set W), 0 < gap ∧ MeasurableSet good ∧
        ENNReal.ofReal (1-1/(D : ℝ)) ≤ μ good ∧
        ∀ w ∈ good, ∀ i j : Fin D, i < j →
          gap ≤ bohrNativeSoftEnergy μ raw lam b₀ Φ w i -
            bohrNativeSoftEnergy μ raw lam b₀ Φ w j := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), native_annular_wall_extension h hb₀] with D hD hExt
  intro μ inst raw hraw hRaw
  obtain ⟨S,hS,f,hf,hmatch⟩ := hExt
  let q := canonicalHeatQ lam
  let a := bohrRawWallScale q
  let b := rawNativeRadius lam
  let wall := bohrOrderedSpectrum D (-b) b
  let s := bohrRawSafeSpacing D (2*b) (bohrRawPotentialMajorant q)
  let bad := raw ⁻¹' bohrRawAdjacentGaps D s
  let good := raw ⁻¹' wall ∩ badᶜ
  let c := 1/(2*Φ*(-Real.log q)^2)
  let d := 1/(4*Φ)
  let U := 2*c+c*(bohrRawWallFactor q-1+S/a)
  let gap := (2*c*(d*plusBohrEpsilon D)^2/(2*(Real.sqrt (U^2+d^2))^3))*(c/a*(s/2))
  let latent (w : W) := f (nativeAnnularModes μ raw lam w)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have ha : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.2 (sub_pos.2 hq₁))
  have hb : 0 < b := mul_pos ha (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one q))
  have hD₁ : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hs : 0 < s := by
    unfold s bohrRawSafeSpacing
    exact div_pos (mul_pos (div_pos (mul_pos (by norm_num) hb)
      (mul_pos (by linarith) (sub_pos.mpr hD₁))) (Real.exp_pos _)) (by positivity)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have hplus : 0 < plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hgap : 0 < gap := by unfold gap; positivity
  have hWallAE := native_raw_wall_ae μ raw hraw lam hRaw
  have he (w : W) (hw : raw w ∈ wall) :
      softBohrEnergy q Φ (fun i => latent w (raw w i)) = bohrNativeSoftEnergy μ raw lam b₀ Φ w := by
    unfold bohrNativeSoftEnergy
    congr 1
    funext i
    exact (hmatch _ _ (hw.2 i)).1
  refine ⟨?_, gap, good, hgap, ?_, ?_, ?_⟩
  · filter_upwards [hWallAE] with w hw
    rw [← he w hw]
    have hmono : StrictMonoOn (latent w) (Icc (-b) b) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf _).continuous.continuousOn
        (fun t ht => (by norm_num : (0 : ℝ) < 1/2).trans_le
          (hmatch _ _ (interior_subset ht)).2.2)
    have hanti : StrictAnti (selectedBohrEnergy q Φ (fun i => latent w (raw w i))) := by
      intro i j hij
      have hlat := hmono (hw.2 i) (hw.2 j) (hw.1 hij)
      have hdiv := div_lt_div_of_pos_right hlat ha
      have hscaled := mul_lt_mul_of_pos_left (sub_lt_sub_left hdiv (1 : ℝ)) hc
      simpa [selectedBohrEnergy, c, a, bohrRawWallScale, div_eq_mul_inv, mul_comm] using hscaled
    exact (soft_bohr_energy_strict_mono (mul_pos hd hplus)
      (by positivity : 0 < 1/(Φ*(-Real.log q)^2))).comp_strictAnti hanti
  · exact ((bohrOrderedSpectrum_measurable _ _ _).preimage hraw).inter
      ((bohrRawAdjacentGaps_measurable D s).preimage hraw).compl
  · have hBad : MeasurableSet bad := (bohrRawAdjacentGaps_measurable D s).preimage hraw
    have hm : μ bad ≤ ENNReal.ofReal (1/(D : ℝ)) := by
      change μ (raw ⁻¹' bohrRawAdjacentGaps D s) ≤ _
      rw [← Measure.map_apply hraw (bohrRawAdjacentGaps_measurable D s), hRaw]
      exact (bohr_soft_actual_raw_spacing_normalized hD hq₀ hq₁).2
    have heq : μ good = μ badᶜ := by
      apply measure_congr
      filter_upwards [hWallAE] with w hw
      apply propext
      change (raw w ∈ wall ∧ w ∈ badᶜ) ↔ w ∈ badᶜ
      exact and_iff_right hw
    rw [heq, measure_compl hBad (measure_ne_top μ _), measure_univ,
      ENNReal.ofReal_sub 1 (by positivity : 0 ≤ (1 : ℝ)/D), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hm _
  · intro w hw i j hij
    rw [← he w hw.1]
    have hh := bohr_soft_spectral_gap_return hD hq₀ hq₁ hΦ hS hs (raw w) (latent w)
      hw.1 hw.2 (hf _) (fun t ht => (hmatch _ _ ht).2.1) (fun t ht => (hmatch _ _ ht).2.2)
    exact (hh.2.2 i j hij).1

set_option maxHeartbeats 1500000 in
/-- The deterministic ideal clock consumes the literal before-input
scalar law and its exact-centered annular map. The matrix second-moment
price is carried explicitly and the auxiliary extension never changes
any sampled level on the certified success event. -/
theorem bohr_native_soft_ideal_recovery {W : Type*} [MeasurableSpace W]
    {lam b₀ : ℝ} (h : 0 < lam) (hb₀ : 0 < b₀) :
    ∀ᶠ D : ℕ in atTop, ∀ (μ : Measure W) [IsProbabilityMeasure μ]
      {Φ g Ω δ M τ : ℝ}, 0 < Φ → 0 < g → 0 < Ω → ∀ (hδ : 0 < δ), 0 < M → 0 < τ →
      ∀ (raw : W → Fin D → ℝ), Measurable raw →
      Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential (canonicalHeatQ lam))
        (-rawNativeRadius lam) (rawNativeRadius lam) →
      ∀ (B : W → Matrix (Fin D) (Fin D) ℂ), (∀ i j, Measurable fun x => B x i j) →
      (Measurable fun x => ‖B x‖) →
      (∫⁻ x, ENNReal.ofReal (‖B x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (M ^ 2) →
      ∃ (N : ℕ) (good : Set (W × ℝ)), MeasurableSet good ∧
        ENNReal.ofReal (1 - 2 / (D : ℝ) - (D - 1 : ℝ) / (D : ℝ) ^ 2) ≤
          (μ.prod softBohrUniform) good ∧
        ∀ p ∈ good, ∀ n ≥ N,
          let E := bohrNativeSoftEnergy μ raw lam b₀ Φ p.1
          let O := selectedBohrCoupling (canonicalHeatQ lam) (softBohrCoupling (B p.1) p.2)
          ∃ decoder : KrausFamily (BohrRadiation E n) (Fin D)
              (Option (BohrRadiation E n)),
            ∀ (r : ℕ) (X : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ),
              traceNorm (krausMap (KrausFamily.withReference (Fin r)
                ((bohrRetainedRadiationChannel E O g Ω hδ.le n).comp decoder)).op X - X) ≤
                  τ * traceNorm X := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), native_annular_wall_extension h hb₀] with D hD hExt
  intro μ inst Φ g Ω δ M τ hΦ hg hΩ hδ hM hτ raw hraw hRaw B hB hNorm hMoment
  obtain ⟨S,hS,f,hf,hmatch⟩ := hExt
  let q := canonicalHeatQ lam
  let b := rawNativeRadius lam
  let wall := bohrOrderedSpectrum D (-b) b
  let latent (w : W) := f (nativeAnnularModes μ raw lam w)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  obtain ⟨N,good,hGood,hMass,hRec⟩ :=
    soft_bohr_high_probability_ideal_recovery μ hD hq₀ hq₁ hΦ hg hΩ hδ hM hS hτ
      raw hraw hRaw latent (fun w => hf _) (fun w t ht => (hmatch _ _ ht).2.1)
      (fun w t ht => (hmatch _ _ ht).2.2) B hB hNorm hMoment
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  let support := (raw ⁻¹' wall) ×ˢ (univ : Set ℝ)
  have hs : MeasurableSet support :=
    ((bohrOrderedSpectrum_measurable _ _ _).preimage hraw).prod MeasurableSet.univ
  have hae : ∀ᵐ p ∂(μ.prod softBohrUniform), p ∈ support := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hs]
    filter_upwards [native_raw_wall_ae μ raw hraw lam hRaw] with w hw
    exact ae_of_all _ fun η => ⟨hw, mem_univ η⟩
  have hMass' : (μ.prod softBohrUniform) good = (μ.prod softBohrUniform) (good ∩ support) := by
    apply measure_congr
    filter_upwards [hae] with p hp
    apply propext
    change p ∈ good ↔ p ∈ good ∧ p ∈ support
    exact (and_iff_left hp).symm
  refine ⟨N,good ∩ support,hGood.inter hs,hMass.trans_eq hMass',?_⟩
  intro p hp n hn
  have hwall : raw p.1 ∈ wall := hp.2.1
  have hE : softBohrEnergy q Φ (fun i => latent p.1 (raw p.1 i)) =
      bohrNativeSoftEnergy μ raw lam b₀ Φ p.1 := by
    unfold bohrNativeSoftEnergy
    congr 1
    funext i
    exact (hmatch _ _ (hwall.2 i)).1
  dsimp only
  rw [← hE]
  exact hRec p hp.1 n hn

private theorem soft_native_off_diagonal_ae {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] {D : ℕ} (hD : 0 < D)
    (B : W → Matrix (Fin D) (Fin D) ℂ) {i j : Fin D} (hij : i ≠ j)
    (hB : Measurable fun w => B w i j) :
    ∀ᵐ p ∂(μ.prod softBohrUniform), softBohrCoupling (B p.1) p.2 i j ≠ 0 := by
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  let k := plusBohrEpsilon D/(D : ℝ)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hk : 0 < k := by unfold k plusBohrEpsilon; positivity
  have hm : Measurable (fun p : W × ℝ => B p.1 i j+((k*p.2 : ℝ) : ℂ)) :=
    (hB.comp measurable_fst).add (Complex.measurable_ofReal.comp
      (measurable_const.mul measurable_snd))
  simp only [softBohrCoupling, hij, if_false]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_const).compl).2
  apply ae_of_all μ
  intro w
  let z := -(B w i j).re/k
  have hz : ∀ᵐ η ∂softBohrUniform, η ≠ z := by
    change {η | η ≠ z} ∈ ae softBohrUniform
    rw [mem_ae_iff, show {η : ℝ | η ≠ z}ᶜ = {z} by ext η; simp]
    simp [softBohrUniform]
  filter_upwards [hz] with η hη
  change B w i j+((k*η : ℝ) : ℂ) ≠ 0
  intro h₀
  have hr : (B w i j).re+k*η=0 := by simpa using congrArg Complex.re h₀
  exact hη ((eq_div_iff hk.ne').2 (by linarith))

/-- In the original product law, a single scalar perturbation gives
strictly positive rates from every excited level to the unique ground. -/
theorem bohr_native_soft_ground_rates {W : Type*} [MeasurableSpace W]
    {lam b₀ Φ g Ω : ℝ} (h : 0 < lam) (hb₀ : 0 < b₀) (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω) :
    ∀ᶠ D : ℕ in atTop, ∀ (μ : Measure W) [IsProbabilityMeasure μ]
      (raw : W → Fin D → ℝ), Measurable raw →
      Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential (canonicalHeatQ lam))
        (-rawNativeRadius lam) (rawNativeRadius lam) →
      ∀ (B : W → Matrix (Fin D) (Fin D) ℂ), (∀ i j, Measurable fun w => B w i j) →
      ∃ ground : Fin D, ∀ᵐ p ∂(μ.prod softBohrUniform), ∀ i, i ≠ ground →
        let E := bohrNativeSoftEnergy μ raw lam b₀ Φ p.1
        let O := selectedBohrCoupling (canonicalHeatQ lam) (softBohrCoupling (B p.1) p.2)
        E ground < E i ∧ 0 < bohrSimpleTransitionRate E O g Ω i ground := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), bohr_native_soft_spectral_gap (W := W) h hb₀ hΦ]
    with D hD hSpectrum
  intro μ inst raw hraw hRaw B hB
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  let ground : Fin D := ⟨D-1, by omega⟩
  have hOrder := (hSpectrum μ raw hraw hRaw).1
  have hPairOrder := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := softBohrUniform)).ae hOrder
  have hEntry : ∀ᵐ p ∂(μ.prod softBohrUniform), ∀ i : Fin D, i ≠ ground →
      softBohrCoupling (B p.1) p.2 ground i ≠ 0 := by
    apply ae_all_iff.2
    intro i
    by_cases hi : i = ground
    · exact ae_of_all _ fun _ hne => (hne hi).elim
    · exact (soft_native_off_diagonal_ae μ (by omega) B (Ne.symm hi) (hB ground i)).mono
        (fun _ hp _ => hp)
  refine ⟨ground, ?_⟩
  filter_upwards [hPairOrder, hEntry] with p hp hEntry'
  intro i hi
  dsimp only
  have hig : i < ground := by
    have hv := i.isLt
    have hn : i.val ≠ D-1 := fun hv => hi (Fin.ext hv)
    change i.val < D-1
    omega
  have hE := hp hig
  let q := canonicalHeatQ lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have hLog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have hScale : 0 < selectedBohrCouplingScale q := by
    unfold selectedBohrCouplingScale
    exact inv_pos.2 (Real.sqrt_pos.2 (mul_pos hLog (pow_pos (sub_pos.2 hq₁) _)))
  have hO : selectedBohrCoupling q (softBohrCoupling (B p.1) p.2) ground i ≠ 0 := by
    unfold selectedBohrCoupling
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hScale.ne') (hEntry' i hi)
  refine ⟨hE, ?_⟩
  rw [bohrSimpleTransitionRate, emissionBath, max_eq_left (sub_pos.2 hE).le]
  exact mul_pos (mul_pos (pow_pos hg _) (div_pos (sub_pos.2 hE) (add_pos hΩ (sub_pos.2 hE))))
    (Complex.normSq_pos.2 hO)

#print axioms bohr_native_soft_ideal_recovery
#print axioms bohr_native_soft_spectral_gap
#print axioms bohr_native_soft_ground_rates

end SixBirdsBH.Replica.Gravitational
