import SixBirdsBH.Replica.Gravitational.WallGramDual
import SixBirdsBH.Replica.Gravitational.SoftClockNeck
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn

def wJac (u b : ℝ) : ℝ :=
  SoftClock.amplitude *
    (SoftClock.cotan (b / 2) * (sin (u * b) * SoftClock.sinWeight u) -
      cos (u * b) * SoftClock.cosWeight u)

theorem weighted_jacobi_sq {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    SoftClock.rho u * SoftClock.geom b * (SoftClock.jacobi u b) ^ 2 = (wJac u b) ^ 2 := by
  have hr : 0 ≤ SoftClock.rho u := (SoftClock.rho_pos hu).le
  have hg : 0 ≤ SoftClock.geom b := by unfold SoftClock.geom; positivity
  have h1 := SoftClock.weighted_jacobi hu hb
  calc SoftClock.rho u * SoftClock.geom b * (SoftClock.jacobi u b) ^ 2
      = (√(SoftClock.rho u) * √(SoftClock.geom b) * SoftClock.jacobi u b) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hg]
    _ = (wJac u b) ^ 2 := by rw [h1]; rfl

theorem wJac_small_bound {u b : ℝ} (hb : 0 < b) :
    |wJac u b| ≤ (SoftClock.amplitude / 2) * √(1 + (2 * u) ^ 2) * b := by
  let hNum (t : ℝ) : ℝ :=
    cosh (t / 2) * sin (u * t) - 2 * u * sinh (t / 2) * cos (u * t)
  have h0 : hNum 0 = 0 := by simp [hNum]
  have hd (t : ℝ) : HasDerivAt hNum ((1 / 2 + 2 * u ^ 2) * sinh (t / 2) * sin (u * t)) t := by
    have h_t2 : HasDerivAt (fun x => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h_cosh : HasDerivAt (fun x => cosh (x / 2)) (sinh (t / 2) * (1 / 2)) t :=
      h_t2.cosh
    have h_sinh : HasDerivAt (fun x => sinh (x / 2)) (cosh (t / 2) * (1 / 2)) t :=
      h_t2.sinh
    have h_ut : HasDerivAt (fun x => u * x) u t := by
      simpa using (hasDerivAt_id t).const_mul u
    have h_sin : HasDerivAt (fun x => sin (u * x)) (cos (u * t) * u) t :=
      h_ut.sin
    have h_cos : HasDerivAt (fun x => cos (u * x)) (-sin (u * t) * u) t :=
      h_ut.cos
    have hA : HasDerivAt (fun x => cosh (x / 2) * sin (u * x))
        (sinh (t / 2) * (1 / 2) * sin (u * t) + cosh (t / 2) * (cos (u * t) * u)) t :=
      h_cosh.mul h_sin
    have hB : HasDerivAt (fun x => 2 * u * sinh (x / 2) * cos (u * x))
        ((2 * u * (cosh (t / 2) * (1 / 2))) * cos (u * t) +
          (2 * u * sinh (t / 2)) * (-sin (u * t) * u)) t :=
      (h_sinh.const_mul (2 * u)).mul h_cos
    exact (hA.sub hB).congr_deriv (by ring)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hd t).hasDerivWithinAt)
    (C := (1 / 2 + 2 * u ^ 2) * sinh (b / 2))
    (fun t ht => by
      have ht_nn : 0 ≤ t / 2 := by linarith [ht.1]
      have ht_le : t / 2 ≤ b / 2 := by linarith [ht.2]
      have hs_nn : 0 ≤ sinh (t / 2) := sinh_nonneg_iff.mpr ht_nn
      have hs_le : sinh (t / 2) ≤ sinh (b / 2) := sinh_le_sinh.mpr ht_le
      have hc_nn : 0 ≤ (1 / 2 + 2 * u ^ 2 : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg hs_nn]
      exact (mul_le_of_le_one_right (mul_nonneg hc_nn hs_nn) (abs_sin_le_one _)).trans
        (mul_le_mul_of_nonneg_left hs_le hc_nn))
    b ⟨hb.le, le_rfl⟩
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  have hsinh_pos : 0 < sinh (b / 2) := sinh_pos_iff.mpr (half_pos hb)
  have hsq_pos : 0 < √(1 + (2 * u) ^ 2) := by positivity
  have hamp_nn : 0 ≤ SoftClock.amplitude := by unfold SoftClock.amplitude; positivity
  have heq : wJac u b = SoftClock.amplitude * (hNum b / (sinh (b / 2) * √(1 + (2 * u) ^ 2))) := by
    unfold wJac SoftClock.cotan SoftClock.sinWeight SoftClock.cosWeight hNum
    field_simp [hsinh_pos.ne', hsq_pos.ne']
  have hid : (1 / 2 + 2 * u ^ 2) / √(1 + (2 * u) ^ 2) = (1 / 2) * √(1 + (2 * u) ^ 2) := by
    have hs2 : √(1 + (2 * u) ^ 2) ^ 2 = 1 + (2 * u) ^ 2 := Real.sq_sqrt (by positivity)
    calc (1 / 2 + 2 * u ^ 2) / √(1 + (2 * u) ^ 2)
        = ((1 + (2 * u) ^ 2) / 2) / √(1 + (2 * u) ^ 2) := by ring
      _ = (√(1 + (2 * u) ^ 2) ^ 2 / 2) / √(1 + (2 * u) ^ 2) := by rw [hs2]
      _ = (1 / 2) * √(1 + (2 * u) ^ 2) := by field_simp [hsq_pos.ne']
  rw [heq, abs_mul, abs_of_nonneg hamp_nn, abs_div,
    abs_of_pos (mul_pos hsinh_pos hsq_pos)]
  calc SoftClock.amplitude * (|hNum b| / (sinh (b / 2) * √(1 + (2 * u) ^ 2)))
      ≤ SoftClock.amplitude *
          (((1 / 2 + 2 * u ^ 2) * sinh (b / 2) * b) / (sinh (b / 2) * √(1 + (2 * u) ^ 2))) := by
        gcongr
    _ = SoftClock.amplitude * (((1 / 2 + 2 * u ^ 2) / √(1 + (2 * u) ^ 2)) * b) := by
        field_simp [hsinh_pos.ne', hsq_pos.ne']
    _ = (SoftClock.amplitude / 2) * √(1 + (2 * u) ^ 2) * b := by
        rw [hid]; ring

theorem wJac_large_bound {u b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) :
    |wJac u b| ≤ SoftClock.amplitude * (SoftClock.cotan (b₀ / 2) + 1) := by
  have hb_pos : 0 < b := hb₀.trans_le hb
  have hcot_nn : 0 ≤ SoftClock.cotan (b / 2) :=
    zero_le_one.trans (SoftClock.cotan_ge (half_pos hb_pos))
  have hcot_le : SoftClock.cotan (b / 2) ≤ SoftClock.cotan (b₀ / 2) :=
    SoftClock.cotan_antitone hb₀ hb
  have hsq_ge : 1 ≤ √(1 + (2 * u) ^ 2) := by
    have h : (1 : ℝ) ≤ 1 + (2 * u) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    simpa using Real.sqrt_le_sqrt h
  have hsw : |SoftClock.sinWeight u| ≤ 1 := by
    unfold SoftClock.sinWeight
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    exact hsq_ge
  have hcw : |SoftClock.cosWeight u| ≤ 1 := by
    unfold SoftClock.cosWeight
    rw [abs_div, abs_of_pos (by positivity : 0 < √(1 + (2 * u) ^ 2)), div_le_one (by positivity)]
    calc |2 * u| = √((2 * u) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(1 + (2 * u) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hamp_nn : 0 ≤ SoftClock.amplitude := by unfold SoftClock.amplitude; positivity
  rw [wJac, abs_mul, abs_of_nonneg hamp_nn]
  refine mul_le_mul_of_nonneg_left ?_ hamp_nn
  calc |SoftClock.cotan (b / 2) * (sin (u * b) * SoftClock.sinWeight u) -
          cos (u * b) * SoftClock.cosWeight u|
      ≤ |SoftClock.cotan (b / 2) * (sin (u * b) * SoftClock.sinWeight u)| +
          |cos (u * b) * SoftClock.cosWeight u| := abs_sub _ _
    _ = SoftClock.cotan (b / 2) * (|sin (u * b)| * |SoftClock.sinWeight u|) +
          |cos (u * b)| * |SoftClock.cosWeight u| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hcot_nn]
    _ ≤ SoftClock.cotan (b₀ / 2) * (1 * 1) + 1 * 1 := by
        exact add_le_add
          (mul_le_mul hcot_le (mul_le_mul (abs_sin_le_one _) hsw (abs_nonneg _) zero_le_one)
            (by positivity) (hcot_nn.trans hcot_le))
          (mul_le_mul (abs_cos_le_one _) hcw (abs_nonneg _) zero_le_one)
    _ = SoftClock.cotan (b₀ / 2) + 1 := by ring

def tracePlusTerm (lam : ℝ) (P : ℝ → ℝ → ℝ) (u b : ℝ) : ℝ :=
  let x := bohrRawRadius lam * cos (lam * u)
  (bohrEmptyScalarPartition b - 1) * bohrMehlerKernel lam x x * (wJac u b) ^ 2 * P x x

def traceMinusTerm (lam : ℝ) (P : ℝ → ℝ → ℝ) (u b : ℝ) : ℝ :=
  let x := bohrRawRadius lam * cos (lam * u)
  bohrMehlerKernel lam x x * (wJac u b) ^ 2 * P x x

def tracePlus (lam b₀ : ℝ) (P : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in Ioo 0 (π / lam) ×ˢ Ioi b₀, tracePlusTerm lam P p.1 p.2

def traceMinus (lam b₀ : ℝ) (P : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in Ioo 0 (π / lam) ×ˢ Ioo 0 b₀, traceMinusTerm lam P p.1 p.2

def traceSplit (lam b₀ : ℝ) (P : ℝ → ℝ → ℝ) : ℝ :=
  tracePlus lam b₀ P - traceMinus lam b₀ P

private theorem diag_kernel_sup {lam : ℝ} (hl : 0 < lam) :
    ∃ K_max : ℝ, 0 ≤ K_max ∧
      ∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
        |bohrMehlerKernel lam x x| ≤ K_max := by
  let a := bohrRawRadius lam
  have hle_w : a ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  let P₀ := patchK lam (window lam)
  have hP₀ : ContDiff ℝ 2 (Function.uncurry P₀) := patch_smooth hl
  have hcomp : IsCompact (Icc (-a) a ×ˢ Icc (-a) a) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K_max, hK_max⟩ := hcomp.exists_bound_of_continuousOn hP₀.continuous.continuousOn
  refine ⟨max 0 K_max, le_max_left _ _, fun x hx => ?_⟩
  have hxm : |x| ≤ window lam := (abs_le.mpr hx).trans hle_w
  rw [← patch_matches hl hxm hxm]
  have hb := hK_max (x, x) ⟨hx, hx⟩
  rw [Real.norm_eq_abs] at hb
  exact hb.trans (le_max_right _ _)

private theorem diag_cont {P₀ : ℝ → ℝ → ℝ} (hP₀ : Continuous (Function.uncurry P₀))
    (a lam : ℝ) : Continuous (fun u : ℝ => P₀ (a * cos (lam * u)) (a * cos (lam * u))) := by
  have heq : (fun u : ℝ => P₀ (a * cos (lam * u)) (a * cos (lam * u))) =
      fun u => Function.uncurry P₀ (a * cos (lam * u), a * cos (lam * u)) := rfl
  rw [heq]
  have hcos : Continuous (fun u : ℝ => a * cos (lam * u)) := by fun_prop
  exact hP₀.comp (hcos.prodMk hcos)

theorem trace_split_bound {lam b₀ : ℝ} (hl : 0 < lam) (hb₀ : 0 < b₀) :
    ∃ T_C : ℝ, 0 ≤ T_C ∧
      ∀ (P : ℝ → ℝ → ℝ), Measurable (Function.uncurry P) →
        ∀ M_P : ℝ, 0 ≤ M_P →
          (∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam), |P x x| ≤ M_P) →
          IntegrableOn (fun p : ℝ × ℝ => tracePlusTerm lam P p.1 p.2)
            (Ioo 0 (π / lam) ×ˢ Ioi b₀) ∧
          IntegrableOn (fun p : ℝ × ℝ => traceMinusTerm lam P p.1 p.2)
            (Ioo 0 (π / lam) ×ˢ Ioo 0 b₀) ∧
          |traceSplit lam b₀ P| ≤ M_P * T_C := by
  let a := bohrRawRadius lam
  have ha : 0 < a := radius_pos hl
  have hle_w : a ≤ window lam := ((band_inside hl).trans (window_large hl)).le
  obtain ⟨K_max, hK_nn, hK_b⟩ := diag_kernel_sup hl
  let v := ((1 - canonicalHeatQ b₀) * (1 - (canonicalHeatQ b₀) ^ 2))⁻¹
  let C_det := |v| * exp v
  let M_lg := (SoftClock.amplitude * (SoftClock.cotan (b₀ / 2) + 1)) ^ 2
  let M_sm := (SoftClock.amplitude / 2) ^ 2 * (1 + (2 * (π / lam)) ^ 2) * b₀ ^ 2
  let T_plus := (π / lam) * (exp (-2 * b₀) / 2) * (C_det * K_max * M_lg)
  let T_minus := (π / lam) * b₀ * (K_max * M_sm)
  have hC_det_nn : 0 ≤ C_det := by unfold C_det; positivity
  have hM_lg_nn : 0 ≤ M_lg := sq_nonneg _
  have hM_sm_nn : 0 ≤ M_sm := by unfold M_sm; positivity
  have hTp_nn : 0 ≤ T_plus := by unfold T_plus; positivity
  have hTm_nn : 0 ≤ T_minus := by unfold T_minus; positivity
  refine ⟨T_plus + T_minus, add_nonneg hTp_nn hTm_nn, fun P hPm M_P hMp_nn hP_b => ?_⟩
  have hdiag_cont : Continuous (fun u : ℝ =>
      patchK lam (window lam) (a * cos (lam * u)) (a * cos (lam * u))) :=
    diag_cont (patch_smooth hl).continuous a lam
  have hdiag_meas : Measurable (fun u : ℝ => bohrMehlerKernel lam (a * cos (lam * u)) (a * cos (lam * u))) := by
    have heq : (fun u : ℝ => bohrMehlerKernel lam (a * cos (lam * u)) (a * cos (lam * u))) =
        fun u : ℝ => patchK lam (window lam) (a * cos (lam * u)) (a * cos (lam * u)) := by
      ext u
      have hxm : |a * cos (lam * u)| ≤ window lam := by
        have h1 : |a * cos (lam * u)| ≤ a := by
          rw [abs_mul, abs_of_pos ha]
          exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)
        exact h1.trans hle_w
      rw [patch_matches hl hxm hxm]
    rw [heq]
    exact hdiag_cont.measurable
  have hwjac_meas : Measurable (fun p : ℝ × ℝ => wJac p.1 p.2) := by
    unfold wJac SoftClock.amplitude SoftClock.cotan SoftClock.sinWeight SoftClock.cosWeight
    fun_prop
  have hPdiag_meas : Measurable (fun u : ℝ => P (a * cos (lam * u)) (a * cos (lam * u))) := by
    have hc : Continuous (fun u : ℝ => (a * cos (lam * u), a * cos (lam * u))) := by fun_prop
    exact hPm.comp hc.measurable
  have hS_plus : IntegrableOn (fun p : ℝ × ℝ => tracePlusTerm lam P p.1 p.2)
      (Ioo 0 (π / lam) ×ˢ Ioi b₀) := by
    have hdet_meas : Measurable (fun b : ℝ => bohrEmptyScalarPartition (max b₀ b)) :=
      SoftClock.det_meas hb₀
    let g_plus (p : ℝ × ℝ) : ℝ :=
      (bohrEmptyScalarPartition (max b₀ p.2) - 1) *
        bohrMehlerKernel lam (a * cos (lam * p.1)) (a * cos (lam * p.1)) *
        (wJac p.1 p.2) ^ 2 * P (a * cos (lam * p.1)) (a * cos (lam * p.1))
    have hg_meas : Measurable g_plus :=
      (((hdet_meas.comp measurable_snd).sub measurable_const).mul
        (hdiag_meas.comp measurable_fst)).mul (hwjac_meas.pow_const 2) |>.mul
        (hPdiag_meas.comp measurable_fst)
    have h_ae_eq : (fun p : ℝ × ℝ => tracePlusTerm lam P p.1 p.2) =ᵐ[volume.restrict (Ioo 0 (π / lam) ×ˢ Ioi b₀)]
        g_plus := by
      refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)).mono fun p hp => ?_
      have hmax : max b₀ p.2 = p.2 := max_eq_right hp.2.le
      dsimp only [tracePlusTerm, g_plus]
      rw [hmax]
    have hdom_int : IntegrableOn (fun p : ℝ × ℝ => (M_P * (C_det * K_max * M_lg)) * (1 * exp (-2 * p.2)))
        (Ioo 0 (π / lam) ×ˢ Ioi b₀) := by
      have hu_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 (π / lam)) :=
        integrableOn_const measure_Ioo_lt_top.ne
      have hb_int : IntegrableOn (fun b : ℝ => exp (-2 * b)) (Ioi b₀) :=
        integrableOn_exp_mul_Ioi (by norm_num) b₀
      have hprod : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * exp (-2 * p.2))
          ((volume.restrict (Ioo 0 (π / lam))).prod (volume.restrict (Ioi b₀))) :=
        hu_int.integrable.mul_prod hb_int.integrable
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
      exact (hprod.const_mul (M_P * (C_det * K_max * M_lg)))
    refine hdom_int.mono' (hg_meas.aestronglyMeasurable.congr h_ae_eq.symm) ?_
    refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)).mono fun p hp => ?_
    have hb_ge : b₀ ≤ p.2 := hp.2.le
    have hxb : a * cos (lam * p.1) ∈ Icc (-a) a := abs_le.mp
      ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
    have hdet := bohr_empty_scalar_partition_bound hb₀ hb_ge
    have hdet1 : |bohrEmptyScalarPartition p.2 - 1| ≤ C_det * exp (-2 * p.2) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hdet.1)]
      have he : bohrEmptyScalarPartition p.2 - 1 ≤ v * exp v * exp (-2 * p.2) := hdet.2
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self v) (exp_pos v).le) (exp_pos _).le)
    have hK := hK_b _ hxb
    have hW : (wJac p.1 p.2) ^ 2 ≤ M_lg := by
      have hw := wJac_large_bound (u := p.1) hb₀ hb_ge
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    have hP := hP_b _ hxb
    dsimp only [tracePlusTerm]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, sq_abs]
    calc |bohrEmptyScalarPartition p.2 - 1| * |bohrMehlerKernel lam (a * cos (lam * p.1)) (a * cos (lam * p.1))| *
          (wJac p.1 p.2) ^ 2 * |P (a * cos (lam * p.1)) (a * cos (lam * p.1))|
        ≤ (C_det * exp (-2 * p.2)) * K_max * M_lg * M_P := by
          gcongr
      _ = (M_P * (C_det * K_max * M_lg)) * (1 * exp (-2 * p.2)) := by ring
  have hS_minus : IntegrableOn (fun p : ℝ × ℝ => traceMinusTerm lam P p.1 p.2)
      (Ioo 0 (π / lam) ×ˢ Ioo 0 b₀) := by
    have hm_meas : Measurable (fun p : ℝ × ℝ => traceMinusTerm lam P p.1 p.2) :=
      ((hdiag_meas.comp measurable_fst).mul (hwjac_meas.pow_const 2)).mul
        (hPdiag_meas.comp measurable_fst)
    have hfin : volume (Ioo 0 (π / lam) ×ˢ Ioo 0 b₀) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
    refine (integrableOn_const (hs := hfin) (C := M_P * (K_max * M_sm))).mono'
      hm_meas.aestronglyMeasurable ?_
    refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun p hp => ?_
    have hu_pos : 0 < p.1 := hp.1.1
    have hu_le : p.1 ≤ π / lam := hp.1.2.le
    have hb_pos : 0 < p.2 := hp.2.1
    have hb_le : p.2 ≤ b₀ := hp.2.2.le
    have hxb : a * cos (lam * p.1) ∈ Icc (-a) a := abs_le.mp
      ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
    have hK := hK_b _ hxb
    have hW : (wJac p.1 p.2) ^ 2 ≤ M_sm := by
      have hw := wJac_small_bound (u := p.1) hb_pos
      have hu2 : √(1 + (2 * p.1) ^ 2) * p.2 ≤ √(1 + (2 * (π / lam)) ^ 2) * b₀ := by
        refine mul_le_mul (Real.sqrt_le_sqrt ?_) hb_le hb_pos.le (by positivity)
        have : (2 * p.1) ^ 2 ≤ (2 * (π / lam)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      have hamp_nn : 0 ≤ SoftClock.amplitude / 2 := by unfold SoftClock.amplitude; positivity
      have hw' : |wJac p.1 p.2| ≤ (SoftClock.amplitude / 2) * √(1 + (2 * (π / lam)) ^ 2) * b₀ :=
        hw.trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hu2 hamp_nn)
      have hsq : ((SoftClock.amplitude / 2) * √(1 + (2 * (π / lam)) ^ 2) * b₀) ^ 2 = M_sm := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hw' 2).trans_eq hsq
    have hP := hP_b _ hxb
    dsimp only [traceMinusTerm]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, sq_abs]
    calc |bohrMehlerKernel lam (a * cos (lam * p.1)) (a * cos (lam * p.1))| *
          (wJac p.1 p.2) ^ 2 * |P (a * cos (lam * p.1)) (a * cos (lam * p.1))|
        ≤ K_max * M_sm * M_P := by gcongr
      _ = M_P * (K_max * M_sm) := by ring
  have hplus_le : |tracePlus lam b₀ P| ≤ M_P * T_plus := by
    have hint_dom : IntegrableOn (fun p : ℝ × ℝ => (M_P * (C_det * K_max * M_lg)) * (1 * exp (-2 * p.2)))
        (Ioo 0 (π / lam) ×ˢ Ioi b₀) := by
      have hu_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 (π / lam)) :=
        integrableOn_const measure_Ioo_lt_top.ne
      have hb_int : IntegrableOn (fun b : ℝ => exp (-2 * b)) (Ioi b₀) :=
        integrableOn_exp_mul_Ioi (by norm_num) b₀
      have hprod : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * exp (-2 * p.2))
          ((volume.restrict (Ioo 0 (π / lam))).prod (volume.restrict (Ioi b₀))) :=
        hu_int.integrable.mul_prod hb_int.integrable
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
      exact hprod.const_mul (M_P * (C_det * K_max * M_lg))
    have h_ae : ∀ᵐ p ∂(volume.restrict (Ioo 0 (π / lam) ×ˢ Ioi b₀)),
        ‖tracePlusTerm lam P p.1 p.2‖ ≤
          (M_P * (C_det * K_max * M_lg)) * (1 * exp (-2 * p.2)) := by
      refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)).mono fun p hp => ?_
      have hb_ge : b₀ ≤ p.2 := hp.2.le
      have hxb : a * cos (lam * p.1) ∈ Icc (-a) a := abs_le.mp
        ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
      have hdet := bohr_empty_scalar_partition_bound hb₀ hb_ge
      have hdet1 : |bohrEmptyScalarPartition p.2 - 1| ≤ C_det * exp (-2 * p.2) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hdet.1)]
        have he : bohrEmptyScalarPartition p.2 - 1 ≤ v * exp v * exp (-2 * p.2) := hdet.2
        exact he.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self v) (exp_pos v).le) (exp_pos _).le)
      have hK := hK_b _ hxb
      have hW : (wJac p.1 p.2) ^ 2 ≤ M_lg := by
        have hw := wJac_large_bound (u := p.1) hb₀ hb_ge
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      have hP := hP_b _ hxb
      dsimp only [tracePlusTerm]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, sq_abs]
      calc |bohrEmptyScalarPartition p.2 - 1| * |bohrMehlerKernel lam (a * cos (lam * p.1)) (a * cos (lam * p.1))| *
            (wJac p.1 p.2) ^ 2 * |P (a * cos (lam * p.1)) (a * cos (lam * p.1))|
          ≤ (C_det * exp (-2 * p.2)) * K_max * M_lg * M_P := by gcongr
        _ = (M_P * (C_det * K_max * M_lg)) * (1 * exp (-2 * p.2)) := by ring
    have hni := norm_integral_le_of_norm_le hint_dom h_ae
    have hval : ∫ p in Ioo 0 (π / lam) ×ˢ Ioi b₀,
          (M_P * (C_det * K_max * M_lg)) * (1 * exp (-2 * p.2)) = M_P * T_plus := by
      rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun b : ℝ => exp (-2 * b))]
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by positivity), sub_zero, smul_eq_mul, mul_one,
        integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) b₀]
      unfold T_plus
      ring
    rw [tracePlus, ← Real.norm_eq_abs]
    exact hni.trans_eq hval
  have hminus_le : |traceMinus lam b₀ P| ≤ M_P * T_minus := by
    have h_ae : ∀ᵐ p ∂(volume.restrict (Ioo 0 (π / lam) ×ˢ Ioo 0 b₀)),
        ‖traceMinusTerm lam P p.1 p.2‖ ≤ M_P * (K_max * M_sm) := by
      refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun p hp => ?_
      have hu_pos : 0 < p.1 := hp.1.1
      have hu_le : p.1 ≤ π / lam := hp.1.2.le
      have hb_pos : 0 < p.2 := hp.2.1
      have hb_le : p.2 ≤ b₀ := hp.2.2.le
      have hxb : a * cos (lam * p.1) ∈ Icc (-a) a := abs_le.mp
        ((abs_mul a _).trans_le (by rw [abs_of_pos ha]; exact mul_le_of_le_one_right ha.le (abs_cos_le_one _)))
      have hK := hK_b _ hxb
      have hW : (wJac p.1 p.2) ^ 2 ≤ M_sm := by
        have hw := wJac_small_bound (u := p.1) hb_pos
        have hu2 : √(1 + (2 * p.1) ^ 2) * p.2 ≤ √(1 + (2 * (π / lam)) ^ 2) * b₀ := by
          refine mul_le_mul (Real.sqrt_le_sqrt ?_) hb_le hb_pos.le (by positivity)
          have : (2 * p.1) ^ 2 ≤ (2 * (π / lam)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith
        have hamp_nn : 0 ≤ SoftClock.amplitude / 2 := by unfold SoftClock.amplitude; positivity
        have hw' : |wJac p.1 p.2| ≤ (SoftClock.amplitude / 2) * √(1 + (2 * (π / lam)) ^ 2) * b₀ :=
          hw.trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hu2 hamp_nn)
        have hsq : ((SoftClock.amplitude / 2) * √(1 + (2 * (π / lam)) ^ 2) * b₀) ^ 2 = M_sm := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hw' 2).trans_eq hsq
      have hP := hP_b _ hxb
      dsimp only [traceMinusTerm]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, sq_abs]
      calc |bohrMehlerKernel lam (a * cos (lam * p.1)) (a * cos (lam * p.1))| *
            (wJac p.1 p.2) ^ 2 * |P (a * cos (lam * p.1)) (a * cos (lam * p.1))|
          ≤ K_max * M_sm * M_P := by gcongr
        _ = M_P * (K_max * M_sm) := by ring
    have hfin_m : volume (Ioo 0 (π / lam) ×ˢ Ioo 0 b₀) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
    haveI : IsFiniteMeasure (volume.restrict (Ioo 0 (π / lam) ×ˢ Ioo 0 b₀)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_m⟩
    have hni := norm_integral_le_of_norm_le_const h_ae
    have hvol_real : (volume.restrict (Ioo 0 (π / lam) ×ˢ Ioo 0 b₀)).real univ = (π / lam) * b₀ := by
      rw [measureReal_def, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        Real.volume_real_Ioo_of_le (by positivity), Real.volume_real_Ioo_of_le hb₀.le]
      ring
    rw [traceMinus, ← Real.norm_eq_abs]
    calc ‖∫ p in Ioo 0 (π / lam) ×ˢ Ioo 0 b₀, traceMinusTerm lam P p.1 p.2‖
        ≤ M_P * (K_max * M_sm) * ((π / lam) * b₀) := by
          simpa only [hvol_real] using hni
      _ = M_P * T_minus := by unfold T_minus; ring
  refine ⟨hS_plus, hS_minus, ?_⟩
  rw [traceSplit]
  calc |tracePlus lam b₀ P - traceMinus lam b₀ P|
      ≤ |tracePlus lam b₀ P| + |traceMinus lam b₀ P| := abs_sub _ _
    _ ≤ M_P * T_plus + M_P * T_minus := add_le_add hplus_le hminus_le
    _ = M_P * (T_plus + T_minus) := by ring

#print axioms wJac
#print axioms weighted_jacobi_sq
#print axioms wJac_small_bound
#print axioms wJac_large_bound
#print axioms tracePlusTerm
#print axioms traceMinusTerm
#print axioms tracePlus
#print axioms traceMinus
#print axioms traceSplit
#print axioms trace_split_bound

end SixBirdsBH.Replica.Gravitational.WallInverse
