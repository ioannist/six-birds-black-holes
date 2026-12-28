import SixBirdsBH.Replica.Gravitational.BohrGapSeries
import SixBirdsBH.Replica.Gravitational.BohrLogKernel
import SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles

/-! Exact on-support potential of the selected raw q-law. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrBandEquilibrium
open MeasureTheory Set BohrThermalEmissionContinuumReturn
open BohrLogKernel BohrSpectralQuantiles Polynomial.Chebyshev
open scoped Topology

private abbrev radius := bohrRawRadius
private def weight (lam t : ℝ) := radius lam * bohrRawQDensity lam (radius lam*t)

private theorem weight_cont {lam : ℝ} (hl : 0 < lam) : Continuous (weight lam) := by
  have hc : Continuous (bohrRawQDensity lam) :=
    ((bohr_raw_q_profile_smooth hl).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  exact continuous_const.mul (hc.comp (continuous_const.mul continuous_id))

private theorem scale_integral {lam : ℝ} (hl : 0 < lam) (F : ℝ → ℝ) :
    (∫ x, F x * bohrRawQDensity lam x) =
    ∫ t in Icc (-1:ℝ) 1, F (radius lam*t)*weight lam t := by
  let a := radius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  let f (x : ℝ) := F x*bohrRawQDensity lam x
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=(-1:ℝ)) (b:=1) f a
  rw [mul_neg_one,mul_one,smul_eq_mul,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  have hs : (∫ x in Icc (-a) a, f x) = ∫ x, f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    dsimp [f]
    rw [(bohr_raw_q_density_support hl).2 (le_of_not_ge (fun hh => hx (abs_le.mp hh))),mul_zero]
  rw [hs] at h
  refine h.symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp [weight,f,a]
  ring

private theorem m_eq {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    moment (weight lam) n = ∫ y, rawMode lam n y * bohrRawQDensity lam y := by
  have ha := (bohr_raw_radius_lt_wall hl).1
  rw [scale_integral hl]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change _ = (T ℝ n).eval (radius lam*t/radius lam)*_
  rw [mul_div_cancel_left₀ _ ha.ne']
  nth_rw 2 [← Real.cos_arccos ht.1 ht.2]
  rw [T_real_cos]
  norm_cast

private theorem odd_vanish {lam : ℝ} (hl : 0 < lam) (j : ℕ) :
    moment (weight lam) (2*j+1) = 0 := by
  rw [m_eq hl]
  push_cast
  exact odd_moment hl j

private theorem moment_summable {lam : ℝ} (hl : 0 < lam) :
    Summable (moment (weight lam)) := by
  let A (j : ℕ) := canonicalQJacobiAmplitude lam j
  have ha : Summable A := by
    have hg := (summable_int_iff_summable_nat_and_neg.mp (canonical_q_jacobi_exponent_summable lam hl)).1
    apply Summable.of_norm_bounded hg
    intro j
    dsimp only [A]
    have hq : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
    simp [canonicalQJacobiAmplitude,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  have had := (ha.sub (ha.comp_injective (i:=fun k : ℕ => k+1) Nat.succ_injective)).hasSum.div_const (2:ℂ)
  have he := (Complex.hasSum_re had).summable
  apply Summable.even_add_odd
  · apply he.congr
    intro j
    have hh := even_moment hl (j:ℤ)
    have hneg : rawMode lam (-2*(j:ℤ)) = rawMode lam (2*(j:ℤ)) := by
      funext y
      simp [rawMode,neg_mul,T_neg]
    rw [m_eq hl]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [hneg] at hh
    simpa [A] using hh.symm
  · simpa only [odd_vanish hl] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))

private theorem divided_summable {lam : ℝ} (hl : 0 < lam) :
    Summable (fun n : ℕ => |moment (weight lam) n/(n:ℝ)|) := by
  apply Summable.of_norm_bounded (moment_summable hl).abs
  intro n
  rw [Real.norm_eq_abs,abs_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  cases n with
  | zero => simp
  | succ k => exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_pos k)

private theorem log_scale {lam c k : ℝ} (hl : 0 < lam) (hk : 0 < k) :
    (∫ t in Icc (-1:ℝ) 1, Real.log (k*|c-t|)*weight lam t) =
      Real.log k + ∫ t in Icc (-1:ℝ) 1, Real.log |c-t| * weight lam t := by
  let I := Icc (-1:ℝ) 1
  let w := weight lam
  have hw : Continuous w := weight_cont hl
  have hmass : (∫ t in I, w t) = 1 := by
    simpa [I,w] using (scale_integral hl (fun _ => 1)).symm.trans (by simpa using raw_mass hl)
  have hc : IntegrableOn (fun t => Real.log |c-t| * w t) I := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    apply IntervalIntegrable.mul_continuousOn _ hw.continuousOn
    simpa [Real.log_abs] using
      (intervalIntegral.intervalIntegrable_log' (a:=c+1) (b:=c-1)).comp_sub_left c
  have hconst := (hw.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).const_mul (Real.log k)
  calc _ = ∫ t in I, (Real.log k*w t + Real.log |c-t| * w t) := by
         apply integral_congr_ae
         filter_upwards [ae_restrict_of_ae (volume.ae_ne c)] with t ht
         rw [Real.log_mul hk.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr ht.symm)),add_mul]
       _ = _ := by
         rw [integral_add hconst hc,integral_const_mul,hmass,mul_one]

private theorem physical_log {lam : ℝ} (hl : 0 < lam) (c : ℝ) :
    BohrExteriorEquilibrium.logPotential lam (radius lam*c) =
      Real.log (radius lam) + ∫ t in Icc (-1:ℝ) 1, Real.log |c-t| * weight lam t := by
  have ha := (bohr_raw_radius_lt_wall hl).1
  rw [BohrExteriorEquilibrium.logPotential,scale_integral hl,← log_scale hl ha]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [← mul_sub,abs_mul,abs_of_pos ha]

private theorem source_series {lam : ℝ} (hl : 0 < lam) (θ : ℝ) :
    bohrRawPotential (canonicalHeatQ lam) (radius lam*Real.cos θ) =
    -4 * ∑' n : ℕ, Real.cos (n*θ)*(moment (weight lam) n/(n:ℝ)) := by
  let m := moment (weight lam)
  let f (n : ℕ) := Real.cos (n*θ)*(m n/(n:ℝ))
  have hs : Summable f := by
    apply Summable.of_norm_bounded (divided_summable hl)
    intro n
    rw [Real.norm_eq_abs,show f n = _ from rfl,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have he : Summable (fun k : ℕ => f (2*k)) := hs.comp_injective (i:=fun k : ℕ => 2*k) (by intro i j h; dsimp at h; omega)
  have ho : ∀ j, f (2*j+1) = 0 := by
    intro j
    simp [f,m,odd_vanish hl]
  have hsplit : (∑' n, f n) = ∑' j, f (2*(j+1)) := by
    rw [← tsum_even_add_odd (f:=f) he (by simp only [ho]; exact summable_zero)]
    simp only [ho,tsum_zero,add_zero]
    rw [he.tsum_eq_zero_add]
    simp [f]
  change _ = -4 * ∑' n, f n
  rw [hsplit, potential_moment_expansion hl,← tsum_mul_left]
  rw [← tsum_neg]
  apply tsum_congr
  intro j
  have heq := m_eq hl (2*(j+1))
  push_cast at heq
  have ha := (bohr_raw_radius_lt_wall hl).1
  unfold f m
  rw [heq]
  simp only [rawMode,mul_div_cancel_left₀ _ ha.ne',T_real_cos]
  push_cast
  field_simp
  ring

/-- Both hard edges are included. The chemical potential is fixed by the
normalization of the original raw law. -/
theorem on_band {lam x : ℝ} (hl : 0 < lam) (hx : |x| ≤ bohrRawRadius lam) :
    2 * BohrExteriorEquilibrium.logPotential lam x - bohrRawPotential (canonicalHeatQ lam) x =
      2 * Real.log (bohrRawRadius lam / 2) := by
  let a := radius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  let θ := Real.arccos (x/a)
  have hθ : Real.cos θ = x/a := by
    apply Real.cos_arccos
    · apply (le_div_iff₀ ha).mpr
      linarith [(abs_le.mp hx).1]
    · apply (div_le_iff₀ ha).mpr
      linarith [(abs_le.mp hx).2]
  have hx' : radius lam * Real.cos θ = x := by rw [hθ]; exact mul_div_cancel₀ _ ha.ne'
  have hsum := logarithmic_moment_identity (weight lam) (weight_cont hl) (divided_summable hl) θ
  rw [log_scale hl (by norm_num : (0:ℝ)<2)] at hsum
  have hp := source_series hl θ
  rw [← hsum,hx'] at hp
  have hU := physical_log hl (Real.cos θ)
  rw [hx'] at hU
  rw [Real.log_div ha.ne' (by norm_num)]
  linarith


/-- Only the gap between the support and the original wall remains in the
variational hypothesis of the globally continued ensemble. -/
theorem one_cut_from_gap {lam : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let ℓ := 2 * Real.log (a/2)
    (∀ x ∈ Icc (-b) b, a < |x| →
      2 * BohrExteriorEquilibrium.logPotential lam x - bohrRawPotential q x < ℓ) →
    ∃ c : ℝ, 0 < c ∧
      (∀ x ∈ Icc (-a) a, 2 * BohrExteriorEquilibrium.logPotential lam x - bohrC4GlobalPotential q c x = ℓ) ∧
      (∀ x : ℝ, a < |x| → 2 * BohrExteriorEquilibrium.logPotential lam x - bohrC4GlobalPotential q c x < ℓ) := by
  intro a q b ℓ hgap
  exact BohrExteriorEquilibrium.one_cut_from_hard_wall hl (fun _ hx => on_band hl (abs_le.mpr hx)) hgap

open BohrGapSeries
private theorem even_coeff {lam : ℝ} (hl : 0 < lam) (j : ℕ) :
    2*moment (weight lam) (2*j) = coeff lam (j:ℤ) := by
  have hc (i : ℤ) : canonicalQJacobiAmplitude lam i = ((amplitude lam i:ℝ):ℂ) := by
    simp [amplitude,canonicalQJacobiAmplitude]
  have h := even_moment hl (j:ℤ)
  have he : rawMode lam (-2*(j:ℤ)) = rawMode lam (2*(j:ℤ)) := by
    funext y
    simp [rawMode,neg_mul,T_neg]
  rw [he,hc,hc,← Complex.ofReal_sub,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div,Complex.ofReal_re] at h
  rw [m_eq hl]
  push_cast
  unfold coeff
  linarith

private theorem positive_even_sum {f : ℕ → ℝ} (hs : Summable f) (h0 : f 0 = 0)
    (ho : ∀ j, f (2*j+1) = 0) : HasSum (fun j => f (2*(j+1))) (∑' n, f n) := by
  have he : Summable (fun k : ℕ => f (2*k)) := hs.comp_injective (i:=fun k : ℕ => 2*k)
    (by intro i j h; dsimp at h; omega)
  rw [← tsum_even_add_odd (f:=f) he (by simp only [ho]; exact summable_zero)]
  simp only [ho,tsum_zero,add_zero]
  rw [he.tsum_eq_zero_add]
  simp only [mul_zero,h0,zero_add]
  exact (he.comp_injective (i:=fun k : ℕ => k+1) Nat.succ_injective).hasSum

private def frequency (j : ℕ) := 2*((j:ℝ)+1)
private def gapCoeff (lam : ℝ) (j : ℕ) := coeff lam ((j:ℤ)+1)

private theorem exterior_moment_sum {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t) :
    HasSum (fun j : ℕ => gapCoeff lam j * Real.exp (-(frequency j*t))/frequency j)
      (Real.log (radius lam/2)+t - BohrExteriorEquilibrium.logPotential lam (radius lam*Real.cosh t)) := by
  let r := Real.exp (-t)
  let a := radius lam
  let w := weight lam
  let c := Real.cosh t
  let f (n : ℕ) := r^n/(n:ℝ)*moment w n
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hr : 0 < r := Real.exp_pos _
  have hs : HasSum f (-(∫ y in Icc (-1:ℝ) 1, pairLog r 0 (Real.arccos y)*w y)/2) := by
    simpa [f] using regularized_moments w (weight_cont hl) hr.le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht) : r < 1) 0
  have hodd (j : ℕ) : f (2*j+1) = 0 := by simp [f,w,odd_vanish hl]
  have he := (positive_even_sum hs.summable (by simp [f]) hodd).mul_left (2:ℝ)
  rw [hs.tsum_eq] at he
  have hkernel : (∫ y in Icc (-1:ℝ) 1, pairLog r 0 (Real.arccos y)*w y) =
      Real.log (2*r) + ∫ y in Icc (-1:ℝ) 1, Real.log |c-y| * w y := by
    rw [← log_scale hl (mul_pos two_pos hr)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    dsimp only
    rw [exterior_kernel ht,Real.cos_arccos hy.1 hy.2]
    have hn : c-y ≠ 0 := (sub_pos.mpr (hy.2.trans_lt (Real.one_lt_cosh.mpr ht.ne'))).ne'
    rw [Real.log_mul (mul_pos two_pos hr).ne' (abs_ne_zero.mpr hn)]
  rw [hkernel] at he
  convert he using 1
  · funext j
    have hc := even_coeff hl (j+1)
    push_cast at hc
    change gapCoeff lam j * Real.exp (-(frequency j*t))/frequency j = 2 * (r^(2*(j+1))/(↑(2*(j+1)):ℝ)*moment w (2*(j+1)))
    rw [show r^(2*(j+1)) = Real.exp (-(frequency j*t)) by
      dsimp [r,frequency]; rw [← Real.exp_nat_mul]; push_cast; ring_nf]
    dsimp only [frequency,gapCoeff,w]
    push_cast
    rw [← hc]
    ring
  · have hh := physical_log hl c
    rw [hh,Real.log_div ha.ne' (by norm_num),Real.log_mul (by norm_num) hr.ne']
    rw [show Real.log r = -t from Real.log_exp _]
    dsimp only [c,w]
    ring

private theorem potential_cosh_sum {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t) (hwall : 2*t < lam) :
    HasSum (fun j : ℕ => gapCoeff lam j * Real.cosh (frequency j*t)/frequency j)
      (-bohrRawPotential (canonicalHeatQ lam) (radius lam*Real.cosh t)/2) := by
  let f (j : ℕ) := gapCoeff lam j * Real.cosh (frequency j*t)
  have hs : Summable f := (cosh_gap_sign hl ht hwall).1
  have hd : Summable (fun j => f j/frequency j) := by
    apply Summable.of_norm_bounded hs.abs
    intro j
    have hk : 1 ≤ frequency j := by dsimp [frequency]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (zero_le_one.trans hk)]
    exact div_le_self (abs_nonneg _) hk
  have he : bohrRawPotential (canonicalHeatQ lam) (radius lam*Real.cosh t) =
      -2 * ∑' j, f j/frequency j := by
    rw [potential_moment_expansion hl,← tsum_mul_left,← tsum_neg]
    apply tsum_congr
    intro j
    have hm := m_eq hl (2*(j+1))
    have hc := even_coeff hl (j+1)
    push_cast at hc hm
    rw [← hm]
    unfold f frequency gapCoeff
    rw [← hc]
    have ha := (bohr_raw_radius_lt_wall hl).1
    simp only [rawMode,mul_div_cancel_left₀ _ ha.ne',T_real_cosh]
    push_cast
    field_simp
  rw [he,show -(-2 * ∑' j, f j/frequency j)/2 = ∑' j, f j/frequency j by ring]
  exact hd.hasSum

theorem hyperbolic_gap {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t) (hwall : 2*t < lam) :
    let a := bohrRawRadius lam
    let x := a * Real.cosh t
    2*BohrExteriorEquilibrium.logPotential lam x - bohrRawPotential (canonicalHeatQ lam) x <
      2*Real.log (a/2) := by
  intro a x
  have h := (potential_cosh_sum hl ht hwall).sub (exterior_moment_sum hl ht)
  let f (j : ℕ) := gapCoeff lam j * Real.sinh (frequency j*t)/frequency j
  have hh (j : ℕ) : gapCoeff lam j * Real.cosh (frequency j*t)/frequency j -
      gapCoeff lam j * Real.exp (-(frequency j*t))/frequency j = f j := by
    simp only [f,Real.cosh_eq,Real.sinh_eq]
    ring
  change HasSum (fun j => _ - _) _ at h
  simp_rw [hh] at h
  have hsign : t + ∑' j, f j < 0 := integrated_gap_negative hl ht hwall
  rw [h.tsum_eq] at hsign
  change 2*BohrExteriorEquilibrium.logPotential lam (radius lam*Real.cosh t) -
    bohrRawPotential (canonicalHeatQ lam) (radius lam*Real.cosh t) < 2*Real.log (radius lam/2)
  linarith


/-- Both sides of the physical hard wall satisfy the strict Euler inequality
for the very density and potential used by the finite slit ensemble. -/
theorem hard_wall_gap {lam x : ℝ} (hl : 0 < lam)
    (hx : bohrRawRadius lam < |x|)
    (hwall : |x| ≤ bohrRawWallScale (canonicalHeatQ lam)*bohrRawWallFactor (canonicalHeatQ lam)) :
    2*BohrExteriorEquilibrium.logPotential lam x - bohrRawPotential (canonicalHeatQ lam) x <
      2*Real.log (bohrRawRadius lam/2) := by
  let a := radius lam
  let q := canonicalHeatQ lam
  let t := Real.arcosh (|x|/a)
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  have hc : 1 < |x|/a := (one_lt_div ha).mpr hx
  have ht : 0 < t := Real.arcosh_pos hc
  have he : Real.cosh t = |x|/a := Real.cosh_arcosh hc.le
  have hf : bohrRawWallFactor q < Real.cosh (lam/2) := by
    have hh := Real.one_lt_cosh.mpr (div_pos hl two_pos).ne'
    unfold bohrRawWallFactor q canonicalHeatQ
    rw [Real.log_exp,neg_neg]
    linarith [min_le_left ((Real.cosh (lam/2)-1)/4) (lam^2/32)]
  have hw : |x|/a ≤ bohrRawWallFactor q := (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact hwall)
  have hl' : 2*t < lam := by
    have he' : Real.cosh t < Real.cosh (lam/2) := he ▸ hw.trans_lt hf
    have h := Real.cosh_lt_cosh.mp he'
    rw [abs_of_pos ht,abs_of_pos (div_pos hl two_pos)] at h
    linarith
  have H := hyperbolic_gap hl ht hl'
  change 2*BohrExteriorEquilibrium.logPotential lam (a*Real.cosh t) -
    bohrRawPotential q (a*Real.cosh t) < 2*Real.log (a/2) at H
  rw [he,mul_div_cancel₀ _ ha.ne'] at H
  rcases le_or_gt 0 x with hx0 | hx0
  · simpa only [abs_of_nonneg hx0] using H
  · have ⟨_,hev,heq,_,_,_⟩ := bohr_c4_global_potential_properties hl (by norm_num : (0:ℝ) < 1)
    have hV : bohrRawPotential q (-x) = bohrRawPotential q x := by
      have hn : abs (-x) ≤ bohrRawWallScale q * bohrRawWallFactor q := by rwa [abs_neg]
      exact (heq (abs_le.mp hn)).symm.trans ((hev x).trans (heq (abs_le.mp hwall)))
    rw [abs_of_neg hx0,BohrExteriorEquilibrium.log_even,hV] at H
    exact H

/-- Supplies the exact variational field of the BEY package for a single
choice of positive sextic continuation and all real spectral positions. -/
theorem global_variational_equilibrium {lam : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    let q := canonicalHeatQ lam
    ∃ c : ℝ, 0 < c ∧
      (∀ x ∈ Icc (-a) a, 2 * BohrExteriorEquilibrium.logPotential lam x - bohrC4GlobalPotential q c x = 2*Real.log (a/2)) ∧
      (∀ x : ℝ, a < |x| → 2 * BohrExteriorEquilibrium.logPotential lam x - bohrC4GlobalPotential q c x < 2*Real.log (a/2)) :=
  one_cut_from_gap hl (fun _ hw hx => hard_wall_gap hl hx (abs_le.mpr hw))

#print axioms hard_wall_gap
#print axioms global_variational_equilibrium
#print axioms on_band
#print axioms one_cut_from_gap

end SixBirdsBH.Replica.Gravitational.BohrBandEquilibrium
