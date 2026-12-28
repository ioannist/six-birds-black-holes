import SixBirdsBH.Replica.Gravitational.WallGramCovariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real Polynomial.Chebyshev
open scoped ENNReal Topology Interval NNReal
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium

def windingScore (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (U ℝ (n : ℤ)).eval (x / bohrRawRadius lam) / (bohrRawRadius lam * bohrRawQProfile lam x)

def windingBsqTerm (lam b₀ : ℝ) (hl : 0 < lam) (F : ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) / 4) *
    ∫ x, ∫ y, kernelMul lam F x y * (sourceImage lam b₀ n x y) ^ 2
      ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)

def windingBsq (lam b₀ : ℝ) (hl : 0 < lam) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, windingBsqTerm lam b₀ hl F n

def windingBlinTerm (lam b₀ : ℝ) (hl : 0 < lam) (F : ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  2 * √(covWeight lam b₀ (n + 1)) *
    ((∫ y, ∫ x, windingScore lam n x *
        deriv (fun z => kernelMul lam F z y * sourceImage lam b₀ n z y) x
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
     (∫ x, ∫ y, windingScore lam n y *
        deriv (fun z => kernelMul lam F x z * sourceImage lam b₀ n x z) y
        ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)))

def windingBlin (lam b₀ : ℝ) (hl : 0 < lam) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, windingBlinTerm lam b₀ hl F n

private theorem ae_cos_band {a : ℝ} (ha : 0 < a) {P : ℝ → Prop}
    (hP : ∀ᵐ x, x ∈ Icc (-a) a → P x) :
    ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) π)), θ ∈ Ioo (0 : ℝ) π ∧ P (a * cos θ) := by
  let N : Set ℝ := {x ∈ Ioo (-a) a | ¬ P x}
  have hN_vol : volume N = 0 := by
    rw [ae_iff] at hP
    refine measure_mono_null (fun x hx => ?_) hP
    exact fun h => hx.2 (h (Ioo_subset_Icc_self hx.1))
  have harc_diff : DifferentiableOn ℝ (fun x => Real.arccos (x / a)) (Ioo (-a) a) := by
    intro x hx
    have hx_lt : x / a < 1 := (div_lt_one ha).mpr hx.2
    have hx_gt : -1 < x / a := (lt_div_iff₀ ha).mpr (by linarith [hx.1])
    exact ((hasDerivAt_arccos hx_gt.ne' hx_lt.ne).comp x
      ((hasDerivAt_id x).div_const a)).differentiableAt.differentiableWithinAt
  have himg_vol : volume ((fun x => Real.arccos (x / a)) '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (harc_diff.mono (show N ⊆ Ioo (-a) a from fun _ hx => hx.1)) hN_vol
  have hzero_vol : volume ({(0 : ℝ), π} : Set ℝ) = 0 :=
    measure_union_null Real.volume_singleton Real.volume_singleton
  have htot : volume ({(0 : ℝ), π} ∪ (fun x => Real.arccos (x / a)) '' N) = 0 :=
    measure_union_null hzero_vol himg_vol
  have hae : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) π)),
      θ ∈ Icc (0 : ℝ) π ∧ θ ∉ ({(0 : ℝ), π} ∪ (fun x => Real.arccos (x / a)) '' N) :=
    (ae_restrict_mem measurableSet_Icc).and
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr htot))
  refine hae.mono fun θ ⟨hθ_mem, hθ_not⟩ => ?_
  have hθ_ne0 : θ ≠ 0 := fun h => hθ_not (Or.inl (Or.inl h))
  have hθ_nepi : θ ≠ π := fun h => hθ_not (Or.inl (Or.inr h))
  have hθ_ioo : θ ∈ Ioo (0 : ℝ) π :=
    ⟨lt_of_le_of_ne hθ_mem.1 hθ_ne0.symm, lt_of_le_of_ne hθ_mem.2 hθ_nepi⟩
  refine ⟨hθ_ioo, ?_⟩
  have hcos_lt : cos θ < 1 := by
    have h := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hθ_ioo.1.le, hθ_ioo.2.le⟩ hθ_ioo.1
    simpa only [cos_zero] using h
  have hcos_gt : -1 < cos θ := by
    have h := strictAntiOn_cos ⟨hθ_ioo.1.le, hθ_ioo.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hθ_ioo.2
    simpa only [cos_pi] using h
  have hx_ioo : a * cos θ ∈ Ioo (-a) a :=
    ⟨by nlinarith, by nlinarith⟩
  by_contra hnP
  apply hθ_not
  refine Or.inr ⟨a * cos θ, ⟨hx_ioo, hnP⟩, ?_⟩
  dsimp only
  rw [mul_div_cancel_left₀ _ ha.ne', Real.arccos_cos hθ_mem.1 hθ_mem.2]

private theorem lipschitzOn_deriv_bound {a : ℝ} {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Icc (-a) a)) {x : ℝ} (hx : x ∈ Ioo (-a) a)
    (hdiff : DifferentiableAt ℝ f x) : |deriv f x| ≤ (L : ℝ) := by
  have hmem : Icc (-a) a ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
  have hnorm : Tendsto (fun y => ‖(y - x)⁻¹ • (f y - f x)‖) (𝓝[≠] x) (𝓝 ‖deriv f x‖) :=
    (continuous_norm.tendsto _).comp hslope
  have hev : ∀ᶠ y in 𝓝[≠] x, ‖(y - x)⁻¹ • (f y - f x)‖ ≤ (L : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy hne
    rw [smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlip := hf.dist_le_mul y hy x (Ioo_subset_Icc_self hx)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hlip)
  simpa only [Real.norm_eq_abs] using le_of_tendsto hnorm hev

private theorem lipschitzOn_cos_comp {a : ℝ} (ha : 0 < a) {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Icc (-a) a)) :
    LipschitzOnWith (⟨a, ha.le⟩ * L) (fun θ => f (a * cos θ)) (uIcc 0 π) := by
  rw [uIcc_of_le pi_pos.le]
  intro θ₁ hθ₁ θ₂ hθ₂
  have h1 : a * cos θ₁ ∈ Icc (-a) a := abs_le.mp
    ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
  have h2 : a * cos θ₂ ∈ Icc (-a) a := abs_le.mp
    ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have hf_d := hf.dist_le_mul _ h1 _ h2
  simp only [Real.dist_eq] at hf_d
  rw [← mul_sub, abs_mul, abs_of_pos ha] at hf_d
  have hcd := Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hcd
  have htot : |f (a * cos θ₁) - f (a * cos θ₂)| ≤ ((⟨a, ha.le⟩ * L : ℝ≥0) : ℝ) * |θ₁ - θ₂| := by
    calc |f (a * cos θ₁) - f (a * cos θ₂)|
        ≤ (L : ℝ) * (a * |cos θ₁ - cos θ₂|) := hf_d
      _ ≤ (L : ℝ) * (a * |θ₁ - θ₂|) := by gcongr
      _ = ((⟨a, ha.le⟩ * L : ℝ≥0) : ℝ) * |θ₁ - θ₂| := by simp; ring
  exact (ENNReal.ofReal_le_ofReal htot).trans_eq
    (by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.coe_nnreal_eq])

private theorem lipschitzOn_ibp_qLaw {lam : ℝ} (hl : 0 < lam) {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith L f (Icc (-bohrRawRadius lam) (bohrRawRadius lam))) (n : ℕ) :
    Integrable (fun x => windingScore lam n x * deriv f x) (qLaw hl : Measure ℝ) ∧
    (∫ x, windingScore lam n x * deriv f x ∂(qLaw hl : Measure ℝ)) =
      ((n + 1 : ℝ) / 2) *
        (π⁻¹ * ∫ θ in (0 : ℝ)..π, f (bohrRawRadius lam * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := radius_pos hl
  have hprof_cont : Continuous (bohrRawQProfile lam) := (bohr_raw_q_profile_smooth hl).continuous
  have hscore_contOn : ContinuousOn (windingScore lam n) (Icc (-a) a) := by
    intro x hx
    unfold windingScore
    have hden_ne : a * bohrRawQProfile lam x ≠ 0 :=
      (mul_pos ha (bohr_raw_q_profile_positive hl (abs_le.mpr hx))).ne'
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div ?_ ?_ hden_ne
    · exact ((U ℝ (n : ℤ)).continuous.continuousAt).comp ((continuousAt_id.div_const a))
    · exact continuousAt_const.mul (hprof_cont.continuousAt)
  obtain ⟨W_s, hW_s⟩ := isCompact_Icc.exists_bound_of_continuousOn hscore_contOn
  have hdens_cont : Continuous (bohrRawQDensity lam) := density_cont hl
  obtain ⟨D_s, hD_s⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    hdens_cont.continuousOn
  have hf_ac : AbsolutelyContinuousOnInterval f (-a) a := by
    have hsub : uIcc (-a) a = Icc (-a) a := uIcc_of_le (by linarith)
    exact (hsub ▸ hf).absolutelyContinuousOnInterval
  have h_ae_diff : ∀ᵐ x, x ∈ Icc (-a) a → DifferentiableAt ℝ f x := by
    have hsub : uIcc (-a) a = Icc (-a) a := uIcc_of_le (by linarith)
    simpa only [hsub] using hf_ac.ae_differentiableAt
  have h_ae_x : ∀ᵐ x ∂(volume.restrict (Icc (-a) a)),
      x ∈ Ioo (-a) a ∧ DifferentiableAt ℝ f x := by
    have hzero : volume ({-a, a} : Set ℝ) = 0 :=
      measure_union_null Real.volume_singleton Real.volume_singleton
    refine ((ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae h_ae_diff)).and
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)) |>.mono fun x ⟨⟨hx_icc, hxd⟩, hx_ne⟩ => ?_
    have hne1 : x ≠ -a := fun h => hx_ne (Or.inl h)
    have hne2 : x ≠ a := fun h => hx_ne (Or.inr h)
    have hx_ioo : x ∈ Ioo (-a) a :=
      ⟨lt_of_le_of_ne hx_icc.1 hne1.symm, lt_of_le_of_ne hx_icc.2 hne2⟩
    exact ⟨hx_ioo, hxd hx_icc⟩
  have hint_prod : IntegrableOn (fun x => windingScore lam n x * deriv f x * bohrRawQDensity lam x)
      (Icc (-a) a) := by
    have hmeas_int : Measurable (fun x => windingScore lam n x * deriv f x * bohrRawQDensity lam x) := by
      have hws : Measurable (windingScore lam n) := by
        unfold windingScore
        exact (((U ℝ (n : ℤ)).continuous.measurable).comp (measurable_id.div_const a)).div
          (measurable_const.mul hprof_cont.measurable)
      exact (hws.mul (measurable_deriv f)).mul hdens_cont.measurable
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := |W_s| * (L : ℝ) * |D_s|)).mono'
      hmeas_int.aestronglyMeasurable ?_
    refine h_ae_x.mono fun x ⟨hx_ioo, hxd⟩ => ?_
    have hx_icc := Ioo_subset_Icc_self hx_ioo
    have hw : |windingScore lam n x| ≤ |W_s| := by
      have h := hW_s x hx_icc
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_abs_self _)
    have hd : |deriv f x| ≤ (L : ℝ) := lipschitzOn_deriv_bound hf hx_ioo hxd
    have hq : |bohrRawQDensity lam x| ≤ |D_s| := by
      have h := hD_s x hx_icc
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_abs_self _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hw hd (abs_nonneg _) (abs_nonneg _)) hq (abs_nonneg _) (by positivity)
  have hint_q : Integrable (fun x => windingScore lam n x * deriv f x) (qLaw hl : Measure ℝ) := by
    change Integrable _ (volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)))
    rw [integrable_withDensity_iff_integrable_smul'
      ((density_cont hl).measurable.ennreal_ofReal) (by simp)]
    have heq_supp : (fun x => (ENNReal.ofReal (bohrRawQDensity lam x)).toReal •
        (windingScore lam n x * deriv f x)) =
        (Icc (-a) a).indicator (fun x => windingScore lam n x * deriv f x * bohrRawQDensity lam x) := by
      ext x
      rw [smul_eq_mul]
      by_cases hx : x ∈ Icc (-a) a
      · rw [indicator_of_mem hx]
        have hn : 0 ≤ bohrRawQDensity lam x := by
          rcases lt_or_ge |x| a with hlt | hge
          · exact ((bohr_raw_q_density_support hl).1.mpr hlt).le
          · rw [(bohr_raw_q_density_support hl).2 hge]
        rw [ENNReal.toReal_ofReal hn]; ring
      · rw [indicator_of_notMem hx]
        have hzero : bohrRawQDensity lam x = 0 :=
          (bohr_raw_q_density_support hl).2 (le_of_not_ge fun h => hx (abs_le.mp h))
        rw [hzero, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_mul]
    rw [heq_supp]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hint_prod
  refine ⟨hint_q, ?_⟩
  let v (θ : ℝ) := a * cos θ
  have hv (θ : ℝ) : HasDerivAt v (a * -sin θ) θ := (hasDerivAt_cos θ).const_mul a
  have hm : StrictAntiOn v (Icc 0 π) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left (strictAntiOn_cos hx hy hxy) ha
  have hi := (show Continuous v by unfold v; fun_prop).continuousOn.image_Icc_of_antitoneOn
    pi_pos.le hm.antitoneOn
  rw [show v π = -a by simp [v], show v 0 = a by simp [v] ] at hi
  have he : (∫ x in Icc (-a) a, windingScore lam n x * deriv f x * bohrRawQDensity lam x) =
      ∫ x, windingScore lam n x * deriv f x * bohrRawQDensity lam x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(bohr_raw_q_density_support hl).2 (le_of_not_ge fun h => hx (abs_le.mp h)), mul_zero]
  rw [density_expectation hl, ← he, ← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun θ _ => (hv θ).hasDerivWithinAt) hm.injOn]
  have hcos_ae := ae_cos_band ha h_ae_diff
  have hcongr :
      (∫ θ in Icc (0 : ℝ) π, |a * -sin θ| • (windingScore lam n (v θ) * deriv f (v θ) * bohrRawQDensity lam (v θ))) =
      -(2 * π)⁻¹ * ∫ θ in Icc (0 : ℝ) π,
        sin (((n + 1 : ℕ) : ℝ) * θ) * deriv (fun t => f (a * cos t)) θ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Icc
      ((ae_restrict_iff' measurableSet_Icc).mp
        (hcos_ae.mono fun θ ⟨hθ_ioo, hf_diff⟩ => ?_))
    have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ_ioo.1 hθ_ioo.2
    have hcomp_deriv : deriv (fun t => f (a * cos t)) θ = deriv f (a * cos θ) * (-a * sin θ) := by
      have hc : HasDerivAt (fun t => a * cos t) (-a * sin θ) θ :=
        ((hasDerivAt_cos θ).const_mul a).congr_deriv (by ring)
      exact (hf_diff.hasDerivAt.comp θ hc).deriv
    have hprof_pos : 0 < bohrRawQProfile lam (v θ) := by
      refine bohr_raw_q_profile_positive hl ?_
      dsimp only [v]
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (abs_cos_le_one θ)
    have hdens_eq : bohrRawQDensity lam (v θ) =
        bohrRawQProfile lam (v θ) * (a * sin θ) / (2 * π) := by
      have hw : a ^ 2 - v θ ^ 2 = (a * sin θ) ^ 2 := by
        dsimp only [v]
        linear_combination -(a ^ 2) * sin_sq_add_cos_sq θ
      rw [bohrRawQDensity, hw, sqrt_sq (by positivity)]
    have hscore_eq : windingScore lam n (v θ) * (a * sin θ) =
        sin (((n + 1 : ℕ) : ℝ) * θ) / bohrRawQProfile lam (v θ) := by
      unfold windingScore
      dsimp only [v]
      rw [mul_div_cancel_left₀ _ ha.ne']
      have hu := U_real_cos (n := (n : ℤ)) (θ := θ)
      have hcast : ((n : ℤ) + 1 : ℝ) * θ = (((n + 1 : ℕ) : ℝ) * θ) := by push_cast; ring
      rw [hcast] at hu
      dsimp only [v] at hprof_pos
      change ((U ℝ (n : ℤ)).eval (cos θ) / (a * bohrRawQProfile lam (a * cos θ))) * (a * sin θ) =
        sin (((n + 1 : ℕ) : ℝ) * θ) / bohrRawQProfile lam (a * cos θ)
      rw [show ((U ℝ (n : ℤ)).eval (cos θ) / (a * bohrRawQProfile lam (a * cos θ))) * (a * sin θ) =
          ((U ℝ (n : ℤ)).eval (cos θ) * sin θ) / bohrRawQProfile lam (a * cos θ) by
        field_simp [ha.ne', hprof_pos.ne'], hu]
    rw [smul_eq_mul, mul_neg, abs_neg, abs_of_nonneg (by positivity), hcomp_deriv, hdens_eq]
    dsimp only [v]
    calc (a * sin θ) * (windingScore lam n (a * cos θ) * deriv f (a * cos θ) *
          (bohrRawQProfile lam (a * cos θ) * (a * sin θ) / (2 * π)))
        = (windingScore lam n (a * cos θ) * (a * sin θ)) *
            bohrRawQProfile lam (a * cos θ) / (2 * π) * (deriv f (a * cos θ) * (a * sin θ)) := by ring
      _ = (sin (((n + 1 : ℕ) : ℝ) * θ) / bohrRawQProfile lam (a * cos θ)) *
            bohrRawQProfile lam (a * cos θ) / (2 * π) * (deriv f (a * cos θ) * (a * sin θ)) := by
          dsimp only [v] at hscore_eq; rw [hscore_eq]
      _ = -(2 * π)⁻¹ * (sin (((n + 1 : ℕ) : ℝ) * θ) * (deriv f (a * cos θ) * (-a * sin θ))) := by
          dsimp only [v] at hprof_pos
          field_simp [hprof_pos.ne', pi_ne_zero]
  rw [hcongr, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le pi_pos.le]
  let u (θ : ℝ) : ℝ := sin (((n + 1 : ℕ) : ℝ) * θ)
  let w (θ : ℝ) : ℝ := f (a * cos θ)
  have hu_lip : LipschitzOnWith (⟨((n + 1 : ℕ) : ℝ), by positivity⟩ : ℝ≥0) u (uIcc 0 π) := by
    intro θ₁ _ θ₂ _
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have hs := Real.lipschitzWith_sin.dist_le_mul (((n + 1 : ℕ) : ℝ) * θ₁) (((n + 1 : ℕ) : ℝ) * θ₂)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hs
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))] at hs
    exact (ENNReal.ofReal_le_ofReal hs).trans_eq
      (by rw [ENNReal.ofReal_mul (by positivity), ENNReal.coe_nnreal_eq]; rfl)
  have hu_ac : AbsolutelyContinuousOnInterval u 0 π := hu_lip.absolutelyContinuousOnInterval
  have hw_ac : AbsolutelyContinuousOnInterval w 0 π := (lipschitzOn_cos_comp ha hf).absolutelyContinuousOnInterval
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hu_ac hw_ac
  have hu_deriv : ∀ θ, deriv u θ = ((n + 1 : ℕ) : ℝ) * cos (((n + 1 : ℕ) : ℝ) * θ) := fun θ => by
    have hd : HasDerivAt u (((n + 1 : ℕ) : ℝ) * cos (((n + 1 : ℕ) : ℝ) * θ)) θ :=
      ((hasDerivAt_sin (((n + 1 : ℕ) : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul ((n + 1 : ℕ) : ℝ))).congr_deriv (by ring)
    exact hd.deriv
  have hu0 : u 0 = 0 := by simp [u]
  have hupi : u π = 0 := by
    simpa [u, Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (n + 1)
  rw [hibp, hu0, hupi, zero_mul, zero_mul, _root_.sub_self, _root_.zero_sub]
  have hderiv_congr :
      ∫ θ in (0 : ℝ)..π, deriv u θ * w θ =
      ((n + 1 : ℕ) : ℝ) * ∫ θ in (0 : ℝ)..π, w θ * cos (((n + 1 : ℕ) : ℝ) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hu_deriv θ]; ring
  rw [hderiv_congr]
  dsimp only [w]
  push_cast
  ring

private theorem pair_prod_lipschitzOn {f g : ℝ → ℝ} {s : Set ℝ} {M_f M_g L_f L_g : ℝ≥0}
    (hf_b : ∀ x ∈ s, |f x| ≤ (M_f : ℝ)) (hg_b : ∀ x ∈ s, |g x| ≤ (M_g : ℝ))
    (hf_l : LipschitzOnWith L_f f s) (hg_l : LipschitzOnWith L_g g s) :
    LipschitzOnWith (M_f * L_g + M_g * L_f) (fun x => f x * g x) s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := hf_l.dist_le_mul x hx y hy
  have h2 := hg_l.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h1 h2
  have hbound : |f x * g x - f y * g y| ≤ ((M_f * L_g + M_g * L_f : ℝ≥0) : ℝ) * |x - y| := by
    have hid : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
    rw [hid]
    calc |f x * (g x - g y) + (f x - f y) * g y|
        ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
      _ ≤ (M_f : ℝ) * ((L_g : ℝ) * |x - y|) + ((L_f : ℝ) * |x - y|) * (M_g : ℝ) :=
          add_le_add
            (mul_le_mul (hf_b x hx) h2 (abs_nonneg _) M_f.coe_nonneg)
            (mul_le_mul h1 (hg_b y hy) (abs_nonneg _) (by positivity))
      _ = ((M_f * L_g + M_g * L_f : ℝ≥0) : ℝ) * |x - y| := by push_cast; ring
  calc ENNReal.ofReal |f x * g x - f y * g y|
      ≤ ENNReal.ofReal (((M_f * L_g + M_g * L_f : ℝ≥0) : ℝ) * |x - y|) := ENNReal.ofReal_le_ofReal hbound
    _ = ↑(M_f * L_g + M_g * L_f) * ENNReal.ofReal |x - y| := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.coe_nnreal_eq]

private theorem lipschitzOn_uncurry_slices {F : ℝ → ℝ → ℝ} {a : ℝ} {L : ℝ≥0}
    (hF : LipschitzOnWith L (Function.uncurry F) (Icc (-a) a ×ˢ Icc (-a) a)) :
    (∀ y ∈ Icc (-a) a, LipschitzOnWith L (fun x => F x y) (Icc (-a) a)) ∧
    (∀ x ∈ Icc (-a) a, LipschitzOnWith L (fun y => F x y) (Icc (-a) a)) := by
  refine ⟨fun y hy x₁ hx₁ x₂ hx₂ => ?_, fun x hx y₁ hy₁ y₂ hy₂ => ?_⟩
  · have h := hF (mk_mem_prod hx₁ hy) (mk_mem_prod hx₂ hy)
    have heq : edist (x₁, y) (x₂, y) = edist x₁ x₂ := by
      simp [Prod.edist_eq, edist_self]
    simpa only [Function.uncurry, heq] using h
  · have h := hF (mk_mem_prod hx hy₁) (mk_mem_prod hx hy₂)
    have heq : edist (x, y₁) (x, y₂) = edist y₁ y₂ := by
      simp [Prod.edist_eq, edist_self]
    simpa only [Function.uncurry, heq] using h

private theorem patchK_lipschitz {lam : ℝ} (hl : 0 < lam) :
    ∃ (K_max : ℝ) (L_K : ℝ≥0), 0 ≤ K_max ∧
      (∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        ∀ y ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
          |bohrMehlerKernel lam x y| ≤ K_max) ∧
      LipschitzOnWith L_K (fun p : ℝ × ℝ => bohrMehlerKernel lam p.1 p.2)
        (Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let a := bohrRawRadius lam
  have ha := radius_pos hl
  have hle_w : a ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  let P₀ := patchK lam (window lam)
  have hP₀ : ContDiff ℝ 2 (Function.uncurry P₀) := patch_smooth hl
  have hcomp : IsCompact (Icc (-a) a ×ˢ Icc (-a) a) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K_max, hK_max⟩ := hcomp.exists_bound_of_continuousOn hP₀.continuous.continuousOn
  have hfd_cont : Continuous (fderiv ℝ (Function.uncurry P₀)) :=
    (hP₀.continuous_fderiv (by norm_num))
  obtain ⟨D_K, hD_K⟩ := hcomp.exists_bound_of_continuousOn hfd_cont.continuousOn
  refine ⟨max 0 K_max, ⟨max 0 D_K, le_max_left _ _⟩, le_max_left _ _, ?_, ?_⟩
  · intro x hx y hy
    have hxm : |x| ≤ window lam := (abs_le.mpr hx).trans hle_w
    have hym : |y| ≤ window lam := (abs_le.mpr hy).trans hle_w
    rw [← patch_matches hl hxm hym]
    have hb := hK_max (x, y) ⟨hx, hy⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_right _ _)
  · have hconv : Convex ℝ (Icc (-a) a ×ˢ Icc (-a) a) :=
      (convex_Icc (-a) a).prod (convex_Icc (-a) a)
    have hP₀_lip : LipschitzOnWith ⟨max 0 D_K, le_max_left _ _⟩ (Function.uncurry P₀)
        (Icc (-a) a ×ˢ Icc (-a) a) := by
      refine hconv.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (f := Function.uncurry P₀) ?_ ?_
      · intro p _; exact (hP₀.differentiable (by norm_num)).differentiableAt
      · intro p hp
        change ‖fderiv ℝ (Function.uncurry P₀) p‖ ≤ max 0 D_K
        exact (hD_K p hp).trans (le_max_right _ _)
    intro p hp q hq
    have hpx : |p.1| ≤ window lam := (abs_le.mpr hp.1).trans hle_w
    have hpy : |p.2| ≤ window lam := (abs_le.mpr hp.2).trans hle_w
    have hqx : |q.1| ≤ window lam := (abs_le.mpr hq.1).trans hle_w
    have hqy : |q.2| ≤ window lam := (abs_le.mpr hq.2).trans hle_w
    dsimp only
    rw [← patch_matches hl hpx hpy, ← patch_matches hl hqx hqy]
    exact hP₀_lip hp hq

private theorem symFeature_lipschitz {lam : ℝ} {j : ℕ} (α : SymPair j) :
    ∃ L_α : ℝ≥0,
      LipschitzOnWith L_α (Function.uncurry (symFeature lam α))
        (Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let a := bohrRawRadius lam
  let m : ℕ := α.1.1.val
  let n : ℕ := α.1.2.val
  have heq : Function.uncurry (symFeature lam α) = fun p : ℝ × ℝ =>
      ((T ℝ (m : ℤ)).eval (p.1 / a) * (T ℝ (n : ℤ)).eval (p.2 / a) +
       (T ℝ (n : ℤ)).eval (p.1 / a) * (T ℝ (m : ℤ)).eval (p.2 / a)) / 2 := by
    ext ⟨x, y⟩; rfl
  have hsm : ContDiff ℝ 1 (Function.uncurry (symFeature lam α)) := by
    rw [heq]
    have hTm : ContDiff ℝ 1 (fun t : ℝ => (T ℝ (m : ℤ)).eval t) := by
      simpa only [Polynomial.coe_aeval_eq_eval] using (T ℝ (m : ℤ)).contDiff_aeval (𝕜 := ℝ) 1
    have hTn : ContDiff ℝ 1 (fun t : ℝ => (T ℝ (n : ℤ)).eval t) := by
      simpa only [Polynomial.coe_aeval_eq_eval] using (T ℝ (n : ℤ)).contDiff_aeval (𝕜 := ℝ) 1
    have hf1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 / a) := contDiff_fst.div_const a
    have hf2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.2 / a) := contDiff_snd.div_const a
    exact (((hTm.comp hf1).mul (hTn.comp hf2)).add ((hTn.comp hf1).mul (hTm.comp hf2))).div_const 2
  have hcomp : IsCompact (Icc (-a) a ×ˢ Icc (-a) a) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D_α, hD_α⟩ := hcomp.exists_bound_of_continuousOn
    (hsm.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨⟨max 0 D_α, le_max_left _ _⟩, ?_⟩
  refine ((convex_Icc (-a) a).prod (convex_Icc (-a) a)).lipschitzOnWith_of_nnnorm_fderiv_le
    (𝕜 := ℝ) (f := Function.uncurry (symFeature lam α)) ?_ ?_
  · intro p _; exact (hsm.differentiable (by norm_num)).differentiableAt
  · intro p hp
    change ‖fderiv ℝ (Function.uncurry (symFeature lam α)) p‖ ≤ max 0 D_α
    exact (hD_α p hp).trans (le_max_right _ _)

private theorem patchMul_symFeature_meas {lam : ℝ} (hl : 0 < lam) {j : ℕ} (α : SymPair j) :
    Measurable (fun z : ℝ × ℝ => patchK lam (window lam) z.1 z.2 * symFeature lam α z.1 z.2) :=
  (patchK_cont_uncurry hl).measurable.mul (symFeature_cont lam α).measurable

private theorem cos_kernel_sm_left {G : ℝ → ℝ → ℝ} (hG : Measurable (Function.uncurry G))
    (a c r : ℝ) :
    StronglyMeasurable (fun y : ℝ =>
      r * (π⁻¹ * ∫ θ in Ioc (0 : ℝ) π, G (a * cos θ) y * cos (c * θ))) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 π)
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hker : Measurable (fun z : ℝ × ℝ => G (a * cos z.1) z.2 * cos (c * z.1)) := by
    have hm1 : Measurable (fun z : ℝ × ℝ => G (a * cos z.1) z.2) :=
      hG.comp ((measurable_const.mul continuous_cos.measurable).comp measurable_fst |>.prodMk measurable_snd)
    have hm2 : Measurable (fun z : ℝ × ℝ => cos (c * z.1)) :=
      continuous_cos.measurable.comp (measurable_const.mul measurable_fst)
    exact hm1.mul hm2
  exact (measurable_const.mul (measurable_const.mul hker.stronglyMeasurable.integral_prod_left'.measurable)).stronglyMeasurable

private theorem cos_kernel_sm_right {G : ℝ → ℝ → ℝ} (hG : Measurable (Function.uncurry G))
    (a c r : ℝ) :
    StronglyMeasurable (fun x : ℝ =>
      r * (π⁻¹ * ∫ θ in Ioc (0 : ℝ) π, G x (a * cos θ) * cos (c * θ))) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 π)
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hker : Measurable (fun z : ℝ × ℝ => G z.2 (a * cos z.1) * cos (c * z.1)) := by
    have hm1 : Measurable (fun z : ℝ × ℝ => G z.2 (a * cos z.1)) :=
      hG.comp (measurable_snd.prodMk ((measurable_const.mul continuous_cos.measurable).comp measurable_fst))
    have hm2 : Measurable (fun z : ℝ × ℝ => cos (c * z.1)) :=
      continuous_cos.measurable.comp (measurable_const.mul measurable_fst)
    exact hm1.mul hm2
  exact (measurable_const.mul (measurable_const.mul hker.stronglyMeasurable.integral_prod_left'.measurable)).stronglyMeasurable

theorem winding_bsq_bound {lam b₀ : ℝ} (hl : 0 < lam) (hb₀ : 0 < b₀) :
    ∃ Q₀ : ℝ, 0 ≤ Q₀ ∧ ∀ (j : ℕ) (α : SymPair j),
      (∀ n, Integrable (fun x => ∫ y, kernelMul lam (symFeature lam α) x y *
          (sourceImage lam b₀ n x y) ^ 2 ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ)) ∧
      Summable (windingBsqTerm lam b₀ hl (symFeature lam α)) ∧
      |windingBsq lam b₀ hl (symFeature lam α)| ≤ Q₀ := by
  haveI : IsProbabilityMeasure (qLaw hl : Measure ℝ) := (qLaw hl).2
  let a := bohrRawRadius lam
  have ha := radius_pos hl
  have hch : a ≤ chamber lam := ((band_inside hl).trans (chamber_large hl)).le
  have hwin : a ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  obtain ⟨K_max, _, hK_nn, hK_b, _⟩ := patchK_lipschitz hl
  obtain ⟨K_inv, hK_inv⟩ := inverse_bound hl
  let C_ib := imageBudgetConstant lam b₀ K_inv
  have hP_lip (n : ℕ) : PairLip (chamber lam) (imageBudget lam C_ib n) (windingFactor lam b₀ n) :=
    winding_bound hl hb₀ hK_inv n
  let maj (n : ℕ) : ℝ := (K_max / 4) * ((n + 1 : ℝ) * (imageBudget lam C_ib n) ^ 2)
  have hC_ib_nn : 0 ≤ C_ib := by
    have h0 := (hP_lip 0).nn
    unfold imageBudget at h0
    have hexp_pos : 0 < ((0 + 1 : ℕ) : ℝ) * exp (-(3 * lam / 2) * ((0 + 1 : ℕ) : ℝ)) := by positivity
    exact nonneg_of_mul_nonneg_left (by simpa using h0) hexp_pos
  have h_sum_maj : Summable maj := by
    let r : ℝ := exp (-(3 * lam))
    have hr_norm : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_lt_one_iff.mpr (by linarith)
    have hgeom := (summable_pow_mul_geometric_of_norm_lt_one (k := 3) hr_norm).comp_injective Nat.succ_injective
    refine (hgeom.mul_left ((K_max / 4) * C_ib ^ 2)).congr fun n => ?_
    change (K_max / 4) * C_ib ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 3 * r ^ (n + 1)) = maj n
    have hrn : r ^ (n + 1) = exp (-(3 * lam / 2) * (n + 1 : ℝ)) ^ 2 := by
      dsimp only [r]
      rw [← exp_nat_mul, ← exp_nat_mul]
      congr 1; push_cast; ring
    unfold maj imageBudget
    rw [hrn]; push_cast; ring
  let Q₀ := ∑' n : ℕ, maj n
  have hQ₀_nn : 0 ≤ Q₀ := tsum_nonneg fun n => by
    have hnn := (hP_lip n).nn
    unfold maj; positivity
  have houter_int_all (j : ℕ) (α : SymPair j) (n : ℕ) :
      Integrable (fun x => ∫ y, kernelMul lam (symFeature lam α) x y *
          (sourceImage lam b₀ n x y) ^ 2 ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ) := by
    let μ : Measure ℝ := (qLaw hl : Measure ℝ)
    let G_sq (x y : ℝ) := patchK lam (window lam) x y * symFeature lam α x y * (windingFactor lam b₀ n x y) ^ 2
    have hG_sq_meas : Measurable (Function.uncurry G_sq) :=
      (patchMul_symFeature_meas hl α).mul ((winding_meas hl b₀ n).pow_const 2)
    have houter_sm : StronglyMeasurable (fun x => ∫ y, G_sq x y ∂μ) :=
      hG_sq_meas.stronglyMeasurable.integral_prod_right'
    have hq_supp := q_band hl
    have h_ae_eq : (fun x => ∫ y, G_sq x y ∂μ) =ᵐ[μ]
        (fun x => ∫ y, kernelMul lam (symFeature lam α) x y *
          (sourceImage lam b₀ n x y) ^ 2 ∂μ) := by
      refine hq_supp.mono fun x hx => ?_
      refine integral_congr_ae (hq_supp.mono fun y hy => ?_)
      have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
      have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
      have hxw : |x| ≤ window lam := (abs_le.mpr hx).trans hwin
      have hyw : |y| ≤ window lam := (abs_le.mpr hy).trans hwin
      dsimp only [G_sq, kernelMul]
      rw [patch_matches hl hxw hyw, winding_exact hl n hxc hyc]
    have houter_aesm : AEStronglyMeasurable
        (fun x => ∫ y, kernelMul lam (symFeature lam α) x y *
          (sourceImage lam b₀ n x y) ^ 2 ∂μ) μ :=
      houter_sm.aestronglyMeasurable.congr h_ae_eq
    have hPb := (hP_lip n).nn
    have h_ae_bd : ∀ᵐ x ∂μ,
        ‖∫ y, kernelMul lam (symFeature lam α) x y *
            (sourceImage lam b₀ n x y) ^ 2 ∂μ‖ ≤
          K_max * (imageBudget lam C_ib n) ^ 2 := by
      refine hq_supp.mono fun x hx => ?_
      have h_y_ae : ∀ᵐ y ∂μ,
          ‖kernelMul lam (symFeature lam α) x y * (sourceImage lam b₀ n x y) ^ 2‖ ≤
            K_max * (imageBudget lam C_ib n) ^ 2 := by
        refine hq_supp.mono fun y hy => ?_
        have hxa : |x| ≤ a := abs_le.mpr hx
        have hya : |y| ≤ a := abs_le.mpr hy
        have hxc : |x| ≤ chamber lam := hxa.trans hch
        have hyc : |y| ≤ chamber lam := hya.trans hch
        have hK := hK_b x hx y hy
        have hF := symFeature_abs_le_one hl α hxa hya
        have hR : |sourceImage lam b₀ n x y| ≤ imageBudget lam C_ib n := by
          rw [← winding_exact hl n hxc hyc]
          exact (hP_lip n).size x hxc y hyc
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        unfold kernelMul
        rw [abs_mul]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hF |>.trans hK)
          (pow_le_pow_left₀ (abs_nonneg _) hR 2) (sq_nonneg _) hK_nn
      exact norm_integral_le_of_norm_le_const h_y_ae |>.trans (by rw [probReal_univ, mul_one])
    exact (integrable_const _).mono' houter_aesm h_ae_bd
  refine ⟨Q₀, hQ₀_nn, fun j α => ?_⟩
  have hterm_le (n : ℕ) : |windingBsqTerm lam b₀ hl (symFeature lam α) n| ≤ maj n := by
    have hPb := (hP_lip n).nn
    have hq_supp := q_band hl
    let μ : Measure ℝ := (qLaw hl : Measure ℝ)
    let G_sq (x y : ℝ) := patchK lam (window lam) x y * symFeature lam α x y * (windingFactor lam b₀ n x y) ^ 2
    have hG_sq_meas : Measurable (Function.uncurry G_sq) :=
      (patchMul_symFeature_meas hl α).mul ((winding_meas hl b₀ n).pow_const 2)
    have hinner_le (x : ℝ) (hx : x ∈ Icc (-a) a) :
        |∫ y, kernelMul lam (symFeature lam α) x y * (sourceImage lam b₀ n x y) ^ 2 ∂(qLaw hl : Measure ℝ)| ≤
          K_max * (imageBudget lam C_ib n) ^ 2 := by
      have h_ae : ∀ᵐ y ∂(qLaw hl : Measure ℝ),
          ‖kernelMul lam (symFeature lam α) x y * (sourceImage lam b₀ n x y) ^ 2‖ ≤
            K_max * (imageBudget lam C_ib n) ^ 2 := by
        refine hq_supp.mono fun y hy => ?_
        have hxa : |x| ≤ a := abs_le.mpr hx
        have hya : |y| ≤ a := abs_le.mpr hy
        have hxc : |x| ≤ chamber lam := hxa.trans hch
        have hyc : |y| ≤ chamber lam := hya.trans hch
        have hK := hK_b x hx y hy
        have hF := symFeature_abs_le_one hl α hxa hya
        have hR : |sourceImage lam b₀ n x y| ≤ imageBudget lam C_ib n := by
          rw [← winding_exact hl n hxc hyc]
          exact (hP_lip n).size x hxc y hyc
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        unfold kernelMul
        rw [abs_mul]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hF |>.trans hK)
          (pow_le_pow_left₀ (abs_nonneg _) hR 2) (sq_nonneg _) hK_nn
      have hinner_int : Integrable (fun y => kernelMul lam (symFeature lam α) x y *
          (sourceImage lam b₀ n x y) ^ 2) (qLaw hl : Measure ℝ) := by
        have hy_ae_eq : (fun y => G_sq x y) =ᵐ[μ]
            (fun y => kernelMul lam (symFeature lam α) x y * (sourceImage lam b₀ n x y) ^ 2) := by
          refine hq_supp.mono fun y hy => ?_
          have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
          have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
          have hxw : |x| ≤ window lam := (abs_le.mpr hx).trans hwin
          have hyw : |y| ≤ window lam := (abs_le.mpr hy).trans hwin
          dsimp only [G_sq, kernelMul]
          rw [patch_matches hl hxw hyw, winding_exact hl n hxc hyc]
        have hsm : StronglyMeasurable (fun y => G_sq x y) :=
          (hG_sq_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
        exact (integrable_const _).mono' (hsm.aestronglyMeasurable.congr hy_ae_eq) h_ae
      have _ := hinner_int
      have hni := norm_integral_le_of_norm_le_const h_ae
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hni
    have _ := houter_int_all j α n
    have houter_le :
        |∫ x, ∫ y, kernelMul lam (symFeature lam α) x y * (sourceImage lam b₀ n x y) ^ 2
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)| ≤
          K_max * (imageBudget lam C_ib n) ^ 2 := by
      have h_ae : ∀ᵐ x ∂(qLaw hl : Measure ℝ),
          ‖∫ y, kernelMul lam (symFeature lam α) x y * (sourceImage lam b₀ n x y) ^ 2
              ∂(qLaw hl : Measure ℝ)‖ ≤
            K_max * (imageBudget lam C_ib n) ^ 2 :=
        hq_supp.mono fun x hx => by simpa only [Real.norm_eq_abs] using hinner_le x hx
      have hno := norm_integral_le_of_norm_le_const h_ae
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hno
    rw [windingBsqTerm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) / 4)]
    exact (mul_le_mul_of_nonneg_left houter_le (by positivity)).trans_eq (by unfold maj; ring)
  have hs_abs : Summable (fun n => |windingBsqTerm lam b₀ hl (symFeature lam α) n|) :=
    h_sum_maj.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le
  refine ⟨houter_int_all j α, hs_abs.of_abs, ?_⟩
  rw [windingBsq]
  calc |∑' n, windingBsqTerm lam b₀ hl (symFeature lam α) n|
      ≤ ∑' n, |windingBsqTerm lam b₀ hl (symFeature lam α) n| := by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hs_abs
    _ ≤ ∑' n, maj n := hs_abs.tsum_le_tsum hterm_le h_sum_maj

theorem winding_blin_bound {lam b₀ : ℝ} (hl : 0 < lam) (hb₀ : 0 < b₀) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ (j : ℕ) (α : SymPair j),
      (∀ n, Integrable (fun y => ∫ x, windingScore lam n x *
          deriv (fun z => kernelMul lam (symFeature lam α) z y * sourceImage lam b₀ n z y) x
          ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ)) ∧
      (∀ n, Integrable (fun x => ∫ y, windingScore lam n y *
          deriv (fun z => kernelMul lam (symFeature lam α) x z * sourceImage lam b₀ n x z) y
          ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ)) ∧
      Summable (windingBlinTerm lam b₀ hl (symFeature lam α)) ∧
      |windingBlin lam b₀ hl (symFeature lam α)| ≤ L₀ := by
  haveI : IsProbabilityMeasure (qLaw hl : Measure ℝ) := (qLaw hl).2
  let a := bohrRawRadius lam
  have ha := radius_pos hl
  have hch : a ≤ chamber lam := ((band_inside hl).trans (chamber_large hl)).le
  have hwin : a ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  obtain ⟨K_max, L_K, hK_nn, hK_b, hK_lip⟩ := patchK_lipschitz hl
  obtain ⟨K_inv, hK_inv⟩ := inverse_bound hl
  let C_ib := imageBudgetConstant lam b₀ K_inv
  have hP_lip (n : ℕ) : PairLip (chamber lam) (imageBudget lam C_ib n) (windingFactor lam b₀ n) :=
    winding_bound hl hb₀ hK_inv n
  have hC_ib_nn : 0 ≤ C_ib := by
    have h0 := (hP_lip 0).nn
    unfold imageBudget at h0
    have hexp_pos : 0 < ((0 + 1 : ℕ) : ℝ) * exp (-(3 * lam / 2) * ((0 + 1 : ℕ) : ℝ)) := by positivity
    exact nonneg_of_mul_nonneg_left (by simpa using h0) hexp_pos
  let Z0 := cylinderBound b₀
  have hZ0_nn : 0 ≤ Z0 := by
    have hcb := (covWeight_bounds (lam := lam) hb₀ 0).2
    simp only [covWeight, ↓reduceIte] at hcb
    exact hcb
  let maj (n : ℕ) : ℝ := 2 * √Z0 * ((n + 1 : ℝ) * (K_max * imageBudget lam C_ib n))
  have h_sum_maj : Summable maj := by
    let r : ℝ := exp (-(3 * lam / 2))
    have hr_norm : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_lt_one_iff.mpr (by linarith)
    have hgeom := (summable_pow_mul_geometric_of_norm_lt_one (k := 2) hr_norm).comp_injective Nat.succ_injective
    refine (hgeom.mul_left (2 * √Z0 * K_max * C_ib)).congr fun n => ?_
    change 2 * √Z0 * K_max * C_ib * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) = maj n
    have hrn : r ^ (n + 1) = exp (-(3 * lam / 2) * (n + 1 : ℝ)) := by
      dsimp only [r]
      rw [← exp_nat_mul]
      congr 1; push_cast; ring
    unfold maj imageBudget
    rw [hrn]; push_cast; ring
  let L₀ := ∑' n : ℕ, maj n
  have hL₀_nn : 0 ≤ L₀ := tsum_nonneg fun n => by
    have hnn := (hP_lip n).nn
    unfold maj; positivity
  have hK_slices := lipschitzOn_uncurry_slices (F := bohrMehlerKernel lam) hK_lip
  have h_x_part_int (j : ℕ) (α : SymPair j) (n : ℕ) :
      Integrable (fun y => ∫ x, windingScore lam n x *
          deriv (fun z => kernelMul lam (symFeature lam α) z y * sourceImage lam b₀ n z y) x
          ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ) := by
    obtain ⟨L_α, hα_lip⟩ := symFeature_lipschitz (lam := lam) α
    have hα_slices := lipschitzOn_uncurry_slices hα_lip
    let μ : Measure ℝ := (qLaw hl : Measure ℝ)
    let G (x y : ℝ) := kernelMul lam (symFeature lam α) x y * sourceImage lam b₀ n x y
    let G_mf (x y : ℝ) := patchK lam (window lam) x y * symFeature lam α x y * windingFactor lam b₀ n x y
    let P_n := imageBudget lam C_ib n
    have hPn_nn : 0 ≤ P_n := (hP_lip n).nn
    let Pn_nn : ℝ≥0 := ⟨P_n, hPn_nn⟩
    let Kmax_nn : ℝ≥0 := ⟨K_max, hK_nn⟩
    have hG_mf_meas : Measurable (Function.uncurry G_mf) :=
      (patchMul_symFeature_meas hl α).mul (winding_meas hl b₀ n)
    have hint_sm : StronglyMeasurable (fun y : ℝ =>
        ((n + 1 : ℝ) / 2) * (π⁻¹ * ∫ θ in Ioc (0 : ℝ) π,
          G_mf (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ))) :=
      cos_kernel_sm_left hG_mf_meas a ((n + 1 : ℕ) : ℝ) ((n + 1 : ℝ) / 2)
    have hG_x_lip (y : ℝ) (hy : y ∈ Icc (-a) a) :
        ∃ L_x : ℝ≥0, LipschitzOnWith L_x (fun x => G x y) (Icc (-a) a) := by
      have hKF_lip : LipschitzOnWith (Kmax_nn * L_α + 1 * L_K)
          (fun x => kernelMul lam (symFeature lam α) x y) (Icc (-a) a) :=
        pair_prod_lipschitzOn (fun x hx => hK_b x hx y hy)
          (fun x hx => symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))
          (hK_slices.1 y hy) (hα_slices.1 y hy)
      have hR_lip : LipschitzOnWith Pn_nn (fun x => sourceImage lam b₀ n x y) (Icc (-a) a) := by
        intro x₁ hx₁ x₂ hx₂
        have hx₁c : |x₁| ≤ chamber lam := (abs_le.mpr hx₁).trans hch
        have hx₂c : |x₂| ≤ chamber lam := (abs_le.mpr hx₂).trans hch
        have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
        dsimp only
        rw [← winding_exact hl n hx₁c hyc, ← winding_exact hl n hx₂c hyc]
        have hm := (hP_lip n).move x₁ hx₁c y hyc x₂ hx₂c y hyc
        rw [_root_.sub_self, abs_zero, add_zero] at hm
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
        calc ENNReal.ofReal |windingFactor lam b₀ n x₁ y - windingFactor lam b₀ n x₂ y|
            ≤ ENNReal.ofReal (P_n * |x₁ - x₂|) := ENNReal.ofReal_le_ofReal hm
          _ = ENNReal.ofReal (Pn_nn : ℝ) * ENNReal.ofReal |x₁ - x₂| := ENNReal.ofReal_mul hPn_nn
          _ = (Pn_nn : ℝ≥0∞) * ENNReal.ofReal |x₁ - x₂| := by rw [← ENNReal.coe_nnreal_eq Pn_nn]
      refine ⟨_, pair_prod_lipschitzOn (M_f := Kmax_nn) (M_g := Pn_nn) ?_ ?_ hKF_lip hR_lip⟩
      · intro x hx
        exact (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
          (symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))).trans (hK_b x hx y hy))
      · intro x hx
        have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
        have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
        rw [← winding_exact hl n hxc hyc]
        exact (hP_lip n).size x hxc y hyc
    have h_ae_eq : (fun y : ℝ =>
        ((n + 1 : ℝ) / 2) * (π⁻¹ * ∫ θ in Ioc (0 : ℝ) π,
          G_mf (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ))) =ᵐ[μ]
        (fun y => ∫ x, windingScore lam n x * deriv (fun z => G z y) x ∂μ) := by
      refine (q_band hl).mono fun y hy => ?_
      obtain ⟨L_x, hLx⟩ := hG_x_lip y hy
      have hibp : ∫ x, windingScore lam n x * deriv (fun z => G z y) x ∂(qLaw hl : Measure ℝ) =
          ((n + 1 : ℝ) / 2) * (π⁻¹ * ∫ θ in (0 : ℝ)..π, G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)) :=
        (lipschitzOn_ibp_qLaw hl hLx n).2
      change ((n + 1 : ℝ) / 2) * (π⁻¹ * ∫ θ in Ioc (0 : ℝ) π,
          G_mf (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)) =
        ∫ x, windingScore lam n x * deriv (fun z => G z y) x ∂(qLaw hl : Measure ℝ)
      rw [hibp, intervalIntegral.integral_of_le pi_pos.le]
      congr 2
      refine integral_congr_ae ((ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := π))).mono fun θ _ => ?_)
      have hθa : |a * cos θ| ≤ a :=
        (abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _))
      have hxc : |a * cos θ| ≤ chamber lam := hθa.trans hch
      have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
      have hxw : |a * cos θ| ≤ window lam := hθa.trans ((band_inside hl).trans (window_large hl)).le
      have hyw : |y| ≤ window lam := (abs_le.mpr hy).trans ((band_inside hl).trans (window_large hl)).le
      dsimp only [G_mf, G, kernelMul]
      rw [patch_matches hl hxw hyw, winding_exact hl n hxc hyc]
    have h_ae_bd : ∀ᵐ y ∂(qLaw hl : Measure ℝ),
        ‖∫ x, windingScore lam n x * deriv (fun z => G z y) x ∂(qLaw hl : Measure ℝ)‖ ≤
          ((n + 1 : ℝ) / 2) * (K_max * P_n) := by
      refine (q_band hl).mono fun y hy => ?_
      obtain ⟨L_x, hLx⟩ := hG_x_lip y hy
      have hibp := (lipschitzOn_ibp_qLaw hl hLx n).2
      rw [Real.norm_eq_abs, hibp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr pi_pos.le)]
      have hint : |∫ θ in (0 : ℝ)..π, G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)| ≤
          π * (K_max * P_n) := by
        calc |∫ θ in (0 : ℝ)..π, G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)|
            ≤ ∫ θ in (0 : ℝ)..π, |G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)| :=
              intervalIntegral.abs_integral_le_integral_abs pi_pos.le
          _ ≤ ∫ _θ in (0 : ℝ)..π, K_max * P_n := by
              refine intervalIntegral.integral_mono_on pi_pos.le ?_ intervalIntegral.intervalIntegrable_const
                fun θ hθ => ?_
              · have hc_g : ContinuousOn (fun θ => G (a * cos θ) y) (Icc 0 π) :=
                  (lipschitzOn_cos_comp ha hLx).continuousOn.mono
                    (by rw [uIcc_of_le pi_pos.le])
                have hc_prod : ContinuousOn
                    (fun θ => |G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)|) (Icc 0 π) :=
                  (hc_g.mul (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).abs
                exact hc_prod.intervalIntegrable_of_Icc pi_pos.le
              · have hθx : a * cos θ ∈ Icc (-a) a := abs_le.mp
                  ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
                have hxa : |a * cos θ| ≤ a := abs_le.mpr hθx
                have hya : |y| ≤ a := abs_le.mpr hy
                have hR : |sourceImage lam b₀ n (a * cos θ) y| ≤ P_n := by
                  rw [← winding_exact hl n (hxa.trans hch) (hya.trans hch)]
                  exact (hP_lip n).size _ (hxa.trans hch) y (hya.trans hch)
                rw [abs_mul]
                exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
                  (by
                    dsimp only [G, kernelMul]
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (symFeature_abs_le_one hl α hxa hya)).trans
                      (hK_b _ hθx y hy)) hR (abs_nonneg _) hK_nn)
          _ = π * (K_max * P_n) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      calc π⁻¹ * |∫ θ in (0 : ℝ)..π, G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)|
          ≤ π⁻¹ * (π * (K_max * P_n)) :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr pi_pos.le)
        _ = K_max * P_n := by field_simp [pi_ne_zero]
    exact (integrable_const _).mono' (hint_sm.aestronglyMeasurable.congr h_ae_eq) h_ae_bd
  have h_y_part_int (j : ℕ) (α : SymPair j) (n : ℕ) :
      Integrable (fun x => ∫ y, windingScore lam n y *
          deriv (fun z => kernelMul lam (symFeature lam α) x z * sourceImage lam b₀ n x z) y
          ∂(qLaw hl : Measure ℝ)) (qLaw hl : Measure ℝ) := by
    obtain ⟨L_α, hα_lip⟩ := symFeature_lipschitz (lam := lam) α
    have hα_slices := lipschitzOn_uncurry_slices hα_lip
    let μ : Measure ℝ := (qLaw hl : Measure ℝ)
    let G (x y : ℝ) := kernelMul lam (symFeature lam α) x y * sourceImage lam b₀ n x y
    let G_mf (x y : ℝ) := patchK lam (window lam) x y * symFeature lam α x y * windingFactor lam b₀ n x y
    let P_n := imageBudget lam C_ib n
    have hPn_nn : 0 ≤ P_n := (hP_lip n).nn
    let Pn_nn : ℝ≥0 := ⟨P_n, hPn_nn⟩
    let Kmax_nn : ℝ≥0 := ⟨K_max, hK_nn⟩
    have hG_mf_meas : Measurable (Function.uncurry G_mf) :=
      (patchMul_symFeature_meas hl α).mul (winding_meas hl b₀ n)
    have hint_sm : StronglyMeasurable (fun x : ℝ =>
        ((n + 1 : ℝ) / 2) * (π⁻¹ * ∫ θ in Ioc (0 : ℝ) π,
          G_mf x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ))) :=
      cos_kernel_sm_right hG_mf_meas a ((n + 1 : ℕ) : ℝ) ((n + 1 : ℝ) / 2)
    have hG_y_lip (x : ℝ) (hx : x ∈ Icc (-a) a) :
        ∃ L_y : ℝ≥0, LipschitzOnWith L_y (fun y => G x y) (Icc (-a) a) := by
      have hKF_lip : LipschitzOnWith (Kmax_nn * L_α + 1 * L_K)
          (fun y => kernelMul lam (symFeature lam α) x y) (Icc (-a) a) :=
        pair_prod_lipschitzOn (fun y hy => hK_b x hx y hy)
          (fun y hy => symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))
          (hK_slices.2 x hx) (hα_slices.2 x hx)
      have hR_lip : LipschitzOnWith Pn_nn (fun y => sourceImage lam b₀ n x y) (Icc (-a) a) := by
        intro y₁ hy₁ y₂ hy₂
        have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
        have hy₁c : |y₁| ≤ chamber lam := (abs_le.mpr hy₁).trans hch
        have hy₂c : |y₂| ≤ chamber lam := (abs_le.mpr hy₂).trans hch
        dsimp only
        rw [← winding_exact hl n hxc hy₁c, ← winding_exact hl n hxc hy₂c]
        have hm := (hP_lip n).move x hxc y₁ hy₁c x hxc y₂ hy₂c
        rw [_root_.sub_self, abs_zero, zero_add] at hm
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
        calc ENNReal.ofReal |windingFactor lam b₀ n x y₁ - windingFactor lam b₀ n x y₂|
            ≤ ENNReal.ofReal (P_n * |y₁ - y₂|) := ENNReal.ofReal_le_ofReal hm
          _ = ENNReal.ofReal (Pn_nn : ℝ) * ENNReal.ofReal |y₁ - y₂| := ENNReal.ofReal_mul hPn_nn
          _ = (Pn_nn : ℝ≥0∞) * ENNReal.ofReal |y₁ - y₂| := by rw [← ENNReal.coe_nnreal_eq Pn_nn]
      refine ⟨_, pair_prod_lipschitzOn (M_f := Kmax_nn) (M_g := Pn_nn) ?_ ?_ hKF_lip hR_lip⟩
      · intro y hy
        exact (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
          (symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))).trans (hK_b x hx y hy))
      · intro y hy
        have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
        have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
        rw [← winding_exact hl n hxc hyc]
        exact (hP_lip n).size x hxc y hyc
    have h_ae_eq : (fun x : ℝ =>
        ((n + 1 : ℝ) / 2) * (π⁻¹ * ∫ θ in Ioc (0 : ℝ) π,
          G_mf x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ))) =ᵐ[μ]
        (fun x => ∫ y, windingScore lam n y * deriv (fun z => G x z) y ∂μ) := by
      refine (q_band hl).mono fun x hx => ?_
      obtain ⟨L_y, hLy⟩ := hG_y_lip x hx
      have hibp : ∫ y, windingScore lam n y * deriv (fun z => G x z) y ∂(qLaw hl : Measure ℝ) =
          ((n + 1 : ℝ) / 2) * (π⁻¹ * ∫ θ in (0 : ℝ)..π, G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)) :=
        (lipschitzOn_ibp_qLaw hl hLy n).2
      change ((n + 1 : ℝ) / 2) * (π⁻¹ * ∫ θ in Ioc (0 : ℝ) π,
          G_mf x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)) =
        ∫ y, windingScore lam n y * deriv (fun z => G x z) y ∂(qLaw hl : Measure ℝ)
      rw [hibp, intervalIntegral.integral_of_le pi_pos.le]
      congr 2
      refine integral_congr_ae ((ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := π))).mono fun θ _ => ?_)
      have hθa : |a * cos θ| ≤ a :=
        (abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _))
      have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
      have hyc : |a * cos θ| ≤ chamber lam := hθa.trans hch
      have hxw : |x| ≤ window lam := (abs_le.mpr hx).trans ((band_inside hl).trans (window_large hl)).le
      have hyw : |a * cos θ| ≤ window lam := hθa.trans ((band_inside hl).trans (window_large hl)).le
      dsimp only [G_mf, G, kernelMul]
      rw [patch_matches hl hxw hyw, winding_exact hl n hxc hyc]
    have h_ae_bd : ∀ᵐ x ∂(qLaw hl : Measure ℝ),
        ‖∫ y, windingScore lam n y * deriv (fun z => G x z) y ∂(qLaw hl : Measure ℝ)‖ ≤
          ((n + 1 : ℝ) / 2) * (K_max * P_n) := by
      refine (q_band hl).mono fun x hx => ?_
      obtain ⟨L_y, hLy⟩ := hG_y_lip x hx
      have hibp := (lipschitzOn_ibp_qLaw hl hLy n).2
      rw [Real.norm_eq_abs, hibp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr pi_pos.le)]
      have hint : |∫ θ in (0 : ℝ)..π, G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)| ≤
          π * (K_max * P_n) := by
        calc |∫ θ in (0 : ℝ)..π, G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)|
            ≤ ∫ θ in (0 : ℝ)..π, |G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)| :=
              intervalIntegral.abs_integral_le_integral_abs pi_pos.le
          _ ≤ ∫ _θ in (0 : ℝ)..π, K_max * P_n := by
              refine intervalIntegral.integral_mono_on pi_pos.le ?_ intervalIntegral.intervalIntegrable_const
                fun θ hθ => ?_
              · have hc_g : ContinuousOn (fun θ => G x (a * cos θ)) (Icc 0 π) :=
                  (lipschitzOn_cos_comp ha hLy).continuousOn.mono
                    (by rw [uIcc_of_le pi_pos.le])
                have hc_prod : ContinuousOn
                    (fun θ => |G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)|) (Icc 0 π) :=
                  (hc_g.mul (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).abs
                exact hc_prod.intervalIntegrable_of_Icc pi_pos.le
              · have hθy : a * cos θ ∈ Icc (-a) a := abs_le.mp
                  ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
                have hxa : |x| ≤ a := abs_le.mpr hx
                have hya : |a * cos θ| ≤ a := abs_le.mpr hθy
                have hR : |sourceImage lam b₀ n x (a * cos θ)| ≤ P_n := by
                  rw [← winding_exact hl n (hxa.trans hch) (hya.trans hch)]
                  exact (hP_lip n).size x (hxa.trans hch) _ (hya.trans hch)
                rw [abs_mul]
                exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
                  (by
                    dsimp only [G, kernelMul]
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (symFeature_abs_le_one hl α hxa hya)).trans
                      (hK_b x hx _ hθy)) hR (abs_nonneg _) hK_nn)
          _ = π * (K_max * P_n) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      calc π⁻¹ * |∫ θ in (0 : ℝ)..π, G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)|
          ≤ π⁻¹ * (π * (K_max * P_n)) :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr pi_pos.le)
        _ = K_max * P_n := by field_simp [pi_ne_zero]
    exact (integrable_const _).mono' (hint_sm.aestronglyMeasurable.congr h_ae_eq) h_ae_bd
  refine ⟨L₀, hL₀_nn, fun j α => ?_⟩
  obtain ⟨L_α, hα_lip⟩ := symFeature_lipschitz (lam := lam) α
  have hK_slices := lipschitzOn_uncurry_slices (F := bohrMehlerKernel lam) hK_lip
  have hα_slices := lipschitzOn_uncurry_slices hα_lip
  have hterm_le (n : ℕ) : |windingBlinTerm lam b₀ hl (symFeature lam α) n| ≤ maj n := by
    let G (x y : ℝ) : ℝ := kernelMul lam (symFeature lam α) x y * sourceImage lam b₀ n x y
    let P_n := imageBudget lam C_ib n
    have hPn_nn : 0 ≤ P_n := (hP_lip n).nn
    let Pn_nn : ℝ≥0 := ⟨P_n, hPn_nn⟩
    let Kmax_nn : ℝ≥0 := ⟨K_max, hK_nn⟩
    have hG_sup (x : ℝ) (hx : x ∈ Icc (-a) a) (y : ℝ) (hy : y ∈ Icc (-a) a) :
        |G x y| ≤ K_max * P_n := by
      have hxa : |x| ≤ a := abs_le.mpr hx
      have hya : |y| ≤ a := abs_le.mpr hy
      have hxc : |x| ≤ chamber lam := hxa.trans hch
      have hyc : |y| ≤ chamber lam := hya.trans hch
      have hR : |sourceImage lam b₀ n x y| ≤ P_n := by
        rw [← winding_exact hl n hxc hyc]
        exact (hP_lip n).size x hxc y hyc
      dsimp only [G, kernelMul]
      rw [abs_mul, abs_mul]
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (symFeature_abs_le_one hl α hxa hya)).trans
        (hK_b x hx y hy)) hR (abs_nonneg _) hK_nn
    have hG_x_lip (y : ℝ) (hy : y ∈ Icc (-a) a) :
        ∃ L_x : ℝ≥0, LipschitzOnWith L_x (fun x => G x y) (Icc (-a) a) := by
      have hKF_lip : LipschitzOnWith (Kmax_nn * L_α + 1 * L_K)
          (fun x => kernelMul lam (symFeature lam α) x y) (Icc (-a) a) :=
        pair_prod_lipschitzOn (fun x hx => hK_b x hx y hy)
          (fun x hx => symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))
          (hK_slices.1 y hy) (hα_slices.1 y hy)
      have hR_lip : LipschitzOnWith Pn_nn (fun x => sourceImage lam b₀ n x y) (Icc (-a) a) := by
        intro x₁ hx₁ x₂ hx₂
        have hx₁c : |x₁| ≤ chamber lam := (abs_le.mpr hx₁).trans hch
        have hx₂c : |x₂| ≤ chamber lam := (abs_le.mpr hx₂).trans hch
        have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
        dsimp only
        rw [← winding_exact hl n hx₁c hyc, ← winding_exact hl n hx₂c hyc]
        have hm := (hP_lip n).move x₁ hx₁c y hyc x₂ hx₂c y hyc
        rw [_root_.sub_self, abs_zero, add_zero] at hm
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
        calc ENNReal.ofReal |windingFactor lam b₀ n x₁ y - windingFactor lam b₀ n x₂ y|
            ≤ ENNReal.ofReal (P_n * |x₁ - x₂|) := ENNReal.ofReal_le_ofReal hm
          _ = ENNReal.ofReal (Pn_nn : ℝ) * ENNReal.ofReal |x₁ - x₂| := ENNReal.ofReal_mul hPn_nn
          _ = (Pn_nn : ℝ≥0∞) * ENNReal.ofReal |x₁ - x₂| := by rw [← ENNReal.coe_nnreal_eq Pn_nn]
      refine ⟨_, pair_prod_lipschitzOn (M_f := Kmax_nn) (M_g := Pn_nn) ?_ ?_ hKF_lip hR_lip⟩
      · intro x hx
        exact (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
          (symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))).trans (hK_b x hx y hy))
      · intro x hx
        have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
        have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
        rw [← winding_exact hl n hxc hyc]
        exact (hP_lip n).size x hxc y hyc
    have hG_y_lip (x : ℝ) (hx : x ∈ Icc (-a) a) :
        ∃ L_y : ℝ≥0, LipschitzOnWith L_y (fun y => G x y) (Icc (-a) a) := by
      have hKF_lip : LipschitzOnWith (Kmax_nn * L_α + 1 * L_K)
          (fun y => kernelMul lam (symFeature lam α) x y) (Icc (-a) a) :=
        pair_prod_lipschitzOn (fun y hy => hK_b x hx y hy)
          (fun y hy => symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))
          (hK_slices.2 x hx) (hα_slices.2 x hx)
      have hR_lip : LipschitzOnWith Pn_nn (fun y => sourceImage lam b₀ n x y) (Icc (-a) a) := by
        intro y₁ hy₁ y₂ hy₂
        have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
        have hy₁c : |y₁| ≤ chamber lam := (abs_le.mpr hy₁).trans hch
        have hy₂c : |y₂| ≤ chamber lam := (abs_le.mpr hy₂).trans hch
        dsimp only
        rw [← winding_exact hl n hxc hy₁c, ← winding_exact hl n hxc hy₂c]
        have hm := (hP_lip n).move x hxc y₁ hy₁c x hxc y₂ hy₂c
        rw [_root_.sub_self, abs_zero, zero_add] at hm
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
        calc ENNReal.ofReal |windingFactor lam b₀ n x y₁ - windingFactor lam b₀ n x y₂|
            ≤ ENNReal.ofReal (P_n * |y₁ - y₂|) := ENNReal.ofReal_le_ofReal hm
          _ = ENNReal.ofReal (Pn_nn : ℝ) * ENNReal.ofReal |y₁ - y₂| := ENNReal.ofReal_mul hPn_nn
          _ = (Pn_nn : ℝ≥0∞) * ENNReal.ofReal |y₁ - y₂| := by rw [← ENNReal.coe_nnreal_eq Pn_nn]
      refine ⟨_, pair_prod_lipschitzOn (M_f := Kmax_nn) (M_g := Pn_nn) ?_ ?_ hKF_lip hR_lip⟩
      · intro y hy
        exact (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
          (symFeature_abs_le_one hl α (abs_le.mpr hx) (abs_le.mpr hy))).trans (hK_b x hx y hy))
      · intro y hy
        have hxc : |x| ≤ chamber lam := (abs_le.mpr hx).trans hch
        have hyc : |y| ≤ chamber lam := (abs_le.mpr hy).trans hch
        rw [← winding_exact hl n hxc hyc]
        exact (hP_lip n).size x hxc y hyc
    have h_x_part :
        |∫ y, ∫ x, windingScore lam n x * deriv (fun z => G z y) x
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)| ≤
          ((n + 1 : ℝ) / 2) * (K_max * P_n) := by
      have h_ae : ∀ᵐ y ∂(qLaw hl : Measure ℝ),
          ‖∫ x, windingScore lam n x * deriv (fun z => G z y) x ∂(qLaw hl : Measure ℝ)‖ ≤
            ((n + 1 : ℝ) / 2) * (K_max * P_n) := by
        refine (q_band hl).mono fun y hy => ?_
        obtain ⟨L_x, hLx⟩ := hG_x_lip y hy
        have hibp := (lipschitzOn_ibp_qLaw hl hLx n).2
        rw [Real.norm_eq_abs, hibp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr pi_pos.le)]
        have hint : |∫ θ in (0 : ℝ)..π, G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)| ≤
            π * (K_max * P_n) := by
          calc |∫ θ in (0 : ℝ)..π, G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)|
              ≤ ∫ θ in (0 : ℝ)..π, |G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)| :=
                intervalIntegral.abs_integral_le_integral_abs pi_pos.le
            _ ≤ ∫ _θ in (0 : ℝ)..π, K_max * P_n := by
                refine intervalIntegral.integral_mono_on pi_pos.le ?_ intervalIntegral.intervalIntegrable_const
                  fun θ hθ => ?_
                · have hc_g : ContinuousOn (fun θ => G (a * cos θ) y) (Icc 0 π) :=
                    (lipschitzOn_cos_comp ha hLx).continuousOn.mono
                      (by rw [uIcc_of_le pi_pos.le])
                  have hc_prod : ContinuousOn
                      (fun θ => |G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)|) (Icc 0 π) :=
                    (hc_g.mul (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).abs
                  exact hc_prod.intervalIntegrable_of_Icc pi_pos.le
                · have hθx : a * cos θ ∈ Icc (-a) a := abs_le.mp
                    ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
                  rw [abs_mul]
                  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _) |>.trans (hG_sup _ hθx y hy)
            _ = π * (K_max * P_n) := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        calc π⁻¹ * |∫ θ in (0 : ℝ)..π, G (a * cos θ) y * cos (((n + 1 : ℕ) : ℝ) * θ)|
            ≤ π⁻¹ * (π * (K_max * P_n)) :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr pi_pos.le)
          _ = K_max * P_n := by field_simp [pi_ne_zero]
      have hno := norm_integral_le_of_norm_le_const h_ae
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hno
    have _hx_int := h_x_part_int j α n
    have _hy_int := h_y_part_int j α n
    have h_y_part :
        |∫ x, ∫ y, windingScore lam n y * deriv (fun z => G x z) y
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)| ≤
          ((n + 1 : ℝ) / 2) * (K_max * P_n) := by
      have h_ae : ∀ᵐ x ∂(qLaw hl : Measure ℝ),
          ‖∫ y, windingScore lam n y * deriv (fun z => G x z) y ∂(qLaw hl : Measure ℝ)‖ ≤
            ((n + 1 : ℝ) / 2) * (K_max * P_n) := by
        refine (q_band hl).mono fun x hx => ?_
        obtain ⟨L_y, hLy⟩ := hG_y_lip x hx
        have hibp := (lipschitzOn_ibp_qLaw hl hLy n).2
        rw [Real.norm_eq_abs, hibp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr pi_pos.le)]
        have hint : |∫ θ in (0 : ℝ)..π, G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)| ≤
            π * (K_max * P_n) := by
          calc |∫ θ in (0 : ℝ)..π, G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)|
              ≤ ∫ θ in (0 : ℝ)..π, |G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)| :=
                intervalIntegral.abs_integral_le_integral_abs pi_pos.le
            _ ≤ ∫ _θ in (0 : ℝ)..π, K_max * P_n := by
                refine intervalIntegral.integral_mono_on pi_pos.le ?_ intervalIntegral.intervalIntegrable_const
                  fun θ hθ => ?_
                · have hc_g : ContinuousOn (fun θ => G x (a * cos θ)) (Icc 0 π) :=
                    (lipschitzOn_cos_comp ha hLy).continuousOn.mono
                      (by rw [uIcc_of_le pi_pos.le])
                  have hc_prod : ContinuousOn
                      (fun θ => |G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)|) (Icc 0 π) :=
                    (hc_g.mul (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).abs
                  exact hc_prod.intervalIntegrable_of_Icc pi_pos.le
                · have hθy : a * cos θ ∈ Icc (-a) a := abs_le.mp
                    ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
                  rw [abs_mul]
                  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _) |>.trans (hG_sup x hx _ hθy)
            _ = π * (K_max * P_n) := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        calc π⁻¹ * |∫ θ in (0 : ℝ)..π, G x (a * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)|
            ≤ π⁻¹ * (π * (K_max * P_n)) :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr pi_pos.le)
          _ = K_max * P_n := by field_simp [pi_ne_zero]
      have hno := norm_integral_le_of_norm_le_const h_ae
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hno
    have hW_le : √(covWeight lam b₀ (n + 1)) ≤ √Z0 :=
      Real.sqrt_le_sqrt (covWeight_bounds (lam := lam) hb₀ (n + 1)).2
    have hW_nn : 0 ≤ √(covWeight lam b₀ (n + 1)) := Real.sqrt_nonneg _
    rw [windingBlinTerm, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hW_nn]
    have hsum_parts :
        |(∫ y, ∫ x, windingScore lam n x * deriv (fun z => G z y) x
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
         (∫ x, ∫ y, windingScore lam n y * deriv (fun z => G x z) y
            ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))| ≤
          (n + 1 : ℝ) * (K_max * P_n) := by
      exact (abs_add_le _ _).trans (by linarith [h_x_part, h_y_part])
    calc 2 * √(covWeight lam b₀ (n + 1)) *
          |(∫ y, ∫ x, windingScore lam n x * deriv (fun z => G z y) x
              ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) +
           (∫ x, ∫ y, windingScore lam n y * deriv (fun z => G x z) y
              ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))|
        ≤ 2 * √Z0 * ((n + 1 : ℝ) * (K_max * P_n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW_le (by norm_num)) hsum_parts (abs_nonneg _) (by positivity)
      _ = maj n := rfl
  have hs_abs : Summable (fun n => |windingBlinTerm lam b₀ hl (symFeature lam α) n|) :=
    h_sum_maj.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le
  refine ⟨h_x_part_int j α, h_y_part_int j α, hs_abs.of_abs, ?_⟩
  rw [windingBlin]
  calc |∑' n, windingBlinTerm lam b₀ hl (symFeature lam α) n|
      ≤ ∑' n, |windingBlinTerm lam b₀ hl (symFeature lam α) n| := by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hs_abs
    _ ≤ ∑' n, maj n := hs_abs.tsum_le_tsum hterm_le h_sum_maj

#print axioms windingScore
#print axioms windingBsqTerm
#print axioms windingBsq
#print axioms windingBlinTerm
#print axioms windingBlin
#print axioms winding_bsq_bound
#print axioms winding_blin_bound

end SixBirdsBH.Replica.Gravitational.WallInverse
