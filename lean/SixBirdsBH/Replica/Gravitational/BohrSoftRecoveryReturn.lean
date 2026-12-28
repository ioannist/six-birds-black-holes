import SixBirdsBH.Replica.Gravitational.BohrSoftProbability
import SixBirdsBH.Replica.Gravitational.BohrSoftClock

/-! The selected soft-clock and the good-draw allowances applied to the
same retained radiation law. -/
noncomputable section
open Matrix MeasureTheory Set SixBirdsBH.Recovery SixBirdsQGGR
open SixBirdsBH.Replica.Scrambling
open scoped ENNReal Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

theorem soft_bohr_high_probability_ideal_recovery {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [IsProbabilityMeasure μ] {D : ℕ} (hD : 2 ≤ D)
    {q Φ g Ω δ M S τ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hΦ : 0 < Φ)
    (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ) (hM : 0 < M) (hS : 0 ≤ S) (hτ : 0 < τ)
    (raw : W → Fin D → ℝ) (hraw : Measurable raw)
    (hRawLaw : let b := bohrRawWallScale q * bohrRawWallFactor q
      Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential q) (-b) b)
    (latent : W → ℝ → ℝ) (hlatent : ∀ x, Differentiable ℝ (latent x))
    (hDisp : ∀ x t, t ∈ Icc (-(bohrRawWallScale q * bohrRawWallFactor q))
      (bohrRawWallScale q * bohrRawWallFactor q) → |latent x t - t| ≤ S)
    (hSlope : ∀ x t, t ∈ Icc (-(bohrRawWallScale q * bohrRawWallFactor q))
      (bohrRawWallScale q * bohrRawWallFactor q) → 1 / 2 ≤ deriv (latent x) t)
    (B : W → Matrix (Fin D) (Fin D) ℂ) (hB : ∀ i j, Measurable fun x => B x i j)
    (hNorm : Measurable fun x => ‖B x‖)
    (hMoment : (∫⁻ x, ENNReal.ofReal (‖B x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (M ^ 2)) :
    ∃ (N : ℕ) (good : Set (W × ℝ)), MeasurableSet good ∧
      ENNReal.ofReal (1 - 2 / (D : ℝ) - (D - 1 : ℝ) / (D : ℝ) ^ 2) ≤
        (μ.prod softBohrUniform) good ∧
      ∀ p ∈ good, ∀ n ≥ N,
        let E := softBohrEnergy q Φ (fun i => latent p.1 (raw p.1 i))
        let O := selectedBohrCoupling q (softBohrCoupling (B p.1) p.2)
        ∃ decoder : KrausFamily (BohrRadiation E n) (Fin D) (Option (BohrRadiation E n)),
          ∀ (r : ℕ) (X : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ),
            traceNorm (krausMap (KrausFamily.withReference (Fin r)
              ((bohrRetainedRadiationChannel E O g Ω hδ.le n).comp decoder)).op X - X) ≤
                τ * traceNorm X := by
  let a := bohrRawWallScale q
  let b := a * bohrRawWallFactor q
  let s := bohrRawSafeSpacing D (2 * b) (bohrRawPotentialMajorant q)
  let c := 1 / (2 * Φ * (-Real.log q) ^ 2)
  let dstar := 1 / (4 * Φ)
  let A := c * (bohrRawWallFactor q - 1 + S / a)
  let U := 2 * c + A
  let gap := (2 * c * (dstar * plusBohrEpsilon D) ^ 2 /
    (2 * (Real.sqrt (U ^ 2 + dstar ^ 2)) ^ 3)) * (c / a * (s / 2))
  let R := g ^ 2 * (|selectedBohrCouplingScale q| *
    (M * Real.sqrt (D : ℝ) + 2 * plusBohrEpsilon D)) ^ 2
  let ground : Fin D := ⟨D - 1, by omega⟩
  have hD₀ : 0 < D := by omega
  have hD₂ : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have ha : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁))
  have hb : 0 < b := mul_pos ha (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one q))
  have hD₁ : (1 : ℝ) < D := by linarith
  have hs : 0 < s := by
    unfold s bohrRawSafeSpacing
    exact div_pos (mul_pos (div_pos (mul_pos (by norm_num) hb)
      (mul_pos (by linarith) (sub_pos.mpr hD₁))) (Real.exp_pos _)) (by positivity)
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have hc : 0 < c := by unfold c; positivity
  have heps : 0 < plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hdstar : 0 < dstar := by unfold dstar; positivity
  have hgap : 0 < gap := by unfold gap; positivity
  obtain ⟨N, hN⟩ := soft_bohr_deterministic_ideal_clock (Φ := Φ) hD₀
    hq₀ hq₁ hg hΩ hδ hgap (by positivity : 0 ≤ 2 * c) (by unfold R; positivity : 0 ≤ R) hτ
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  let ν := μ.prod softBohrUniform
  let wall := bohrOrderedSpectrum D (-b) b
  let support := (raw ⁻¹' wall) ×ˢ Icc (1 : ℝ) 2
  let good := support ∩ softBohrGoodDraw raw B ground q M
  have hwall : MeasurableSet wall := bohrOrderedSpectrum_measurable D (-b) b
  have hsupport : MeasurableSet support := (hwall.preimage hraw).prod measurableSet_Icc
  have hraw_support : μ ((raw ⁻¹' wall)ᶜ) = 0 := by
    rw [← preimage_compl, ← Measure.map_apply hraw hwall.compl]
    rw [show Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential q) (-b) b from hRawLaw,
      bohr_raw_spectrum_law_apply _ _ _ hwall.compl]
    simp [wall]
  have heta_support : softBohrUniform ((Icc (1 : ℝ) 2)ᶜ) = 0 := by
    rw [softBohrUniform, Measure.restrict_apply measurableSet_Icc.compl]
    simp
  have hsupport_ae : ∀ᵐ p ∂ν, p ∈ support := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hsupport]
    filter_upwards [mem_ae_iff.mpr hraw_support] with x hx
    filter_upwards [mem_ae_iff.mpr heta_support] with η hη
    exact ⟨hx, hη⟩
  have hgoodmeasure := soft_bohr_good_draw_probability μ hD hq₀ hq₁ hM raw hraw hRawLaw
    B ground (hB ground) hNorm hMoment
  have hmeasure : ν good = ν (softBohrGoodDraw raw B ground q M) := by
    apply measure_congr
    filter_upwards [hsupport_ae] with p hp
    apply propext
    change (p ∈ support ∧ p ∈ softBohrGoodDraw raw B ground q M) ↔
      p ∈ softBohrGoodDraw raw B ground q M
    exact and_iff_right hp
  refine ⟨N, good, hsupport.inter (soft_bohr_good_draw_measurable raw hraw B ground q M
    (hB ground) hNorm), hgoodmeasure.trans_eq hmeasure.symm, ?_⟩
  intro p hp n hn
  dsimp only
  obtain ⟨⟨hpwall, hη⟩, hgood⟩ := hp
  obtain ⟨hraw_gap, hcoupling, hnorm⟩ := hgood
  let E := softBohrEnergy q Φ (fun i => latent p.1 (raw p.1 i))
  have hspec : 0 < gap ∧ StrictAnti E ∧
      ∀ i j : Fin D, i < j → E i - E j ∈ Icc gap (2 * c) :=
    bohr_soft_spectral_gap_return hD hq₀ hq₁ hΦ hS hs (raw p.1) (latent p.1) hpwall hraw_gap
      (hlatent p.1) (hDisp p.1) (hSlope p.1)
  have hground (i : Fin D) (hi : i ≠ ground) : i < ground := by
    have hv := i.isLt
    have hne : i.val ≠ D - 1 := fun hv' => hi (Fin.ext hv')
    show i.val < D - 1
    omega
  have hsmall (i : Fin D) (hi : i ≠ ground) :
      softBohrSmallBallRadius D ≤ ‖softBohrCoupling (B p.1) p.2 ground i‖ :=
    le_of_not_gt fun h => hcoupling ⟨i, hi, h⟩
  have hOnorm : ‖selectedBohrCoupling q (softBohrCoupling (B p.1) p.2)‖ ≤
      |selectedBohrCouplingScale q| * (M * Real.sqrt (D : ℝ) + 2 * plusBohrEpsilon D) := by
    rw [selectedBohrCoupling, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (soft_bohr_perturbation_norm hD₀ (B p.1) hη).trans (add_le_add_left hnorm _)
  exact hN ground n hn hspec.2.1.injective
    (fun i hi => ⟨hspec.2.2 i ground (hground i hi), hsmall i hi⟩)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOnorm 2) (sq_nonneg _))

#print axioms soft_bohr_high_probability_ideal_recovery

end SixBirdsBH.Replica.Gravitational
