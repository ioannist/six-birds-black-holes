import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The half-dimension canonical energy kernel at positive heat
separation. The large-energy region supplies the collision divergence. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Real Topology ENNReal

namespace SixBirdsBH.Replica

def canonicalEdgeDensity (u : ℝ) : ℝ := u * Real.sinh (2*Real.pi*u)/Real.pi^2

def canonicalHalfKernel (u v : ℝ) : ℝ :=
  Real.pi^2/(Real.cosh (Real.pi*(u+v))*Real.cosh (Real.pi*(u-v)))

def canonicalHalfGamma (x : ℝ) : ℂ :=
  Complex.Gamma (1/2+(x : ℂ)*Complex.I)*Complex.Gamma (1/2-(x : ℂ)*Complex.I)

theorem canonical_half_gamma_reflection (x : ℝ) :
    canonicalHalfGamma x = (Real.pi : ℂ)/(Real.cosh (Real.pi*x) : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1/2+(x : ℂ)*Complex.I)
  have hz : (1 : ℂ)-(1/2+(x : ℂ)*Complex.I) = 1/2-(x : ℂ)*Complex.I := by ring
  rw [hz] at h
  have hs : Complex.sin ((Real.pi : ℂ)*(1/2+(x : ℂ)*Complex.I)) =
      (Real.cosh (Real.pi*x) : ℂ) := by
    rw [show (Real.pi : ℂ)*(1/2+(x : ℂ)*Complex.I) =
        (Real.pi : ℂ)/2 + ((Real.pi*x : ℝ) : ℂ)*Complex.I by push_cast; ring,
      Complex.sin_add, Complex.cos_mul_I, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      one_mul,zero_mul,add_zero, Complex.ofReal_cosh]
  rw [hs] at h
  exact h

theorem canonical_half_kernel_gamma (u v : ℝ) :
    (canonicalHalfKernel u v : ℂ) =
      canonicalHalfGamma (u+v)*canonicalHalfGamma (u-v)/Complex.Gamma 1 := by
  rw [Complex.Gamma_one,div_one,canonical_half_gamma_reflection,canonical_half_gamma_reflection]
  simp only [canonicalHalfKernel,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul]
  rw [div_mul_div_comm,pow_two]

private theorem canonical_cosh_le_exp {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (show -x≤x by linarith)
  linarith

theorem canonical_half_kernel_edge_tail (u v : ℝ) (hu : 3 ≤ u) (hv₀ : 1 ≤ v) (hv₁ : v ≤ 2) :
    (1-Real.exp (-12*Real.pi))/2*u ≤ canonicalEdgeDensity u*canonicalHalfKernel u v := by
  let a := Real.pi*(u+v)
  let b := Real.pi*(u-v)
  let d := Real.cosh a * Real.cosh b
  let x := 2*Real.pi*u
  have hπ := Real.pi_pos
  have ha : 0 ≤ a := mul_nonneg hπ.le (by linarith)
  have hb : 0 ≤ b := mul_nonneg hπ.le (by linarith)
  have hu₀ : 0 ≤ u := by linarith
  have hd : 0 < d := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hdBound : d ≤ Real.exp x := by
    calc
      _ ≤ Real.exp a * Real.exp b := mul_le_mul (canonical_cosh_le_exp ha) (canonical_cosh_le_exp hb)
        (Real.cosh_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [a,b,x]; ring
  have hρ : canonicalEdgeDensity u*canonicalHalfKernel u v = (u*Real.sinh x)/d := by
    change (u*Real.sinh x)/Real.pi^2 * (Real.pi^2/d) = _
    field_simp [pow_ne_zero _ hπ.ne',hd.ne']
  have hs : 0 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have h := Real.exp_le_exp.mpr (show -x≤x by linarith)
    linarith
  rw [hρ]
  have hfrac : (u*Real.sinh x)/Real.exp x = (1-Real.exp (-(2*x)))/2*u := by
    rw [Real.sinh_eq,show -(2*x) = -x-x by ring,Real.exp_sub]
    field_simp
  have he : Real.exp (-(2*x)) ≤ Real.exp (-12*Real.pi) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*Real.pi)
    dsimp [x]
    linarith
  calc
    _ ≤ (1-Real.exp (-(2*x)))/2*u := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_left he 1) (by norm_num)) hu₀
    _ = _ := hfrac.symm
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hu₀ hs) hd hdBound

def canonicalEdgeEnergy (Φ u : ℝ) : ℝ := u^2/(4*Φ)

def canonicalEdgeHeatWeight (Φ s u : ℝ) : ℝ :=
  canonicalEdgeDensity u * Real.exp (-s * canonicalEdgeEnergy Φ u)

def canonicalHalfHeat (Φ s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
    ENNReal.ofReal (canonicalEdgeHeatWeight Φ s u * canonicalHalfKernel u v * canonicalEdgeHeatWeight Φ t v)

private theorem canonical_edge_weight_continuous (Φ s : ℝ) :
    Continuous (canonicalEdgeHeatWeight Φ s) := by
  unfold canonicalEdgeHeatWeight canonicalEdgeDensity canonicalEdgeEnergy
  fun_prop

private theorem canonical_edge_density_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ canonicalEdgeDensity u := by
  have hx : 0 ≤ 2*Real.pi*u := by positivity
  have hs : 0 ≤ Real.sinh (2*Real.pi*u) := by
    rw [Real.sinh_eq]
    have h := Real.exp_le_exp.mpr (show -(2*Real.pi*u) ≤ 2*Real.pi*u by linarith)
    linarith
  exact div_nonneg (mul_nonneg hu hs) (by positivity)

private theorem canonical_edge_weight_nonneg (Φ s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ canonicalEdgeHeatWeight Φ s u :=
  mul_nonneg (canonical_edge_density_nonneg hu) (Real.exp_pos _).le

theorem canonical_gaussian_edge_tail (a l : ℝ) (ha : 0 < a) :
    (∫ u in Ioi l, u * Real.exp (-a*u^2)) = Real.exp (-a*l^2)/(2*a) := by
  let F (u : ℝ) := -(1/(2*a)) * Real.exp (-a*u^2)
  have hd (u : ℝ) : HasDerivAt F (u*Real.exp (-a*u^2)) u := by
    have h := ((((hasDerivAt_id u).pow 2).const_mul (-a)).exp).const_mul (-(1/(2*a)))
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply,id_eq]
    field_simp [ha.ne']
    ring
  have hI : IntegrableOn (fun u : ℝ => u*Real.exp (-a*u^2)) (Ioi l) :=
    (integrable_mul_exp_neg_mul_sq ha).integrableOn
  have hpow : Tendsto (fun u : ℝ => u^2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have harg := hpow.const_mul_atTop_of_neg (neg_neg_of_pos ha)
    simpa only [F,mul_zero,Function.comp_apply] using (Real.tendsto_exp_atBot.comp harg).const_mul (-(1/(2*a)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hI hlim]
  unfold F
  ring

def canonicalHalfHeatCollisionConstant (β Φ : ℝ) : ℝ :=
  Φ*(1-Real.exp (-12*Real.pi))*Real.exp (-1) *
    (∫ v in Icc (1 : ℝ) 2, canonicalEdgeHeatWeight Φ β v)

theorem canonical_half_heat_collision_constant_pos (β Φ : ℝ) (hΦ : 0 < Φ) :
    0 < canonicalHalfHeatCollisionConstant β Φ := by
  unfold canonicalHalfHeatCollisionConstant
  have hπ := Real.pi_pos
  have hd : 0 < 1-Real.exp (-12*Real.pi) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hInt : 0 < (∫ v in Icc (1 : ℝ) 2, canonicalEdgeHeatWeight Φ β v) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    refine intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2)
      (canonical_edge_weight_continuous Φ β).continuousOn
      (fun v hv => canonical_edge_weight_nonneg Φ β (zero_lt_one.trans hv.1).le) ?_
    refine ⟨1,by norm_num,?_⟩
    unfold canonicalEdgeHeatWeight canonicalEdgeDensity
    have hS : 0 < Real.sinh (2*Real.pi*1) := by
      rw [Real.sinh_eq]
      have h := Real.exp_lt_exp.mpr (show -(2*Real.pi*1) < 2*Real.pi*1 by linarith)
      linarith
    exact mul_pos (div_pos (mul_pos zero_lt_one hS) (by positivity)) (Real.exp_pos _)
  exact mul_pos (mul_pos (mul_pos hΦ hd) (Real.exp_pos _)) hInt

/-- In the same half-dimension gamma kernel, the original collision
region `u > 3`, `1 ≤ v ≤ 2` gives the inverse-gap lower bound. -/
theorem canonical_half_heat_collision_lower (β Φ s : ℝ) (hΦ : 0 < Φ) (hs : 0 < s)
    (hsΦ : s ≤ 4*Φ/9) :
    ENNReal.ofReal (canonicalHalfHeatCollisionConstant β Φ / s) ≤ canonicalHalfHeat Φ s (β-s) := by
  let a := s/(4*Φ)
  let B (v : ℝ) := canonicalEdgeHeatWeight Φ β v
  let d := (1-Real.exp (-12*Real.pi))/2
  let P (u v : ℝ) :=
    canonicalEdgeHeatWeight Φ s u * canonicalHalfKernel u v * canonicalEdgeHeatWeight Φ (β-s) v
  have hπ := Real.pi_pos
  have hd : 0 ≤ d := by
    dsimp [d]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by norm_num)
  have ha : 0 < a := div_pos hs (by positivity)
  have hX : IntegrableOn (fun u => u*Real.exp (-a*u^2)) (Ioi (3 : ℝ)) :=
    (integrable_mul_exp_neg_mul_sq ha).integrableOn
  have hB : IntegrableOn B (Icc (1 : ℝ) 2) :=
    (canonical_edge_weight_continuous Φ β).continuousOn.integrableOn_compact isCompact_Icc
  have hV : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun v hv => zero_lt_one.trans_le hv.1
  have hU : Ioi (3 : ℝ) ⊆ Ioi 0 := fun u hu => (by norm_num : (0 : ℝ) < 3).trans hu
  have hheat (v : ℝ) (hv : v ∈ Icc (1 : ℝ) 2) :
      B v ≤ canonicalEdgeHeatWeight Φ (β-s) v := by
    unfold B canonicalEdgeHeatWeight
    apply mul_le_mul_of_nonneg_left _ (canonical_edge_density_nonneg (hV hv).le)
    apply Real.exp_le_exp.mpr
    have hp : 0 ≤ canonicalEdgeEnergy Φ v := by unfold canonicalEdgeEnergy; positivity
    linarith [mul_nonneg hs.le hp]
  have hpoint (u v : ℝ) (hu : u ∈ Ioi (3 : ℝ)) (hv : v ∈ Icc (1 : ℝ) 2) :
      (u * Real.exp (-a*u^2)) * (d*B v) ≤ P u v := by
    have hb := canonical_edge_weight_nonneg Φ β (hV hv).le
    have hU' := canonical_half_kernel_edge_tail u v hu.le hv.1 hv.2
    have hfac : 0 ≤ d*u*Real.exp (-a*u^2) := mul_nonneg (mul_nonneg hd (hU hu).le) (Real.exp_pos _).le
    have hu' := mul_le_mul_of_nonneg_right hU' (Real.exp_pos (-a*u^2)).le
    have he : -a*u^2 = -s*canonicalEdgeEnergy Φ u := by dsimp [a,canonicalEdgeEnergy]; ring
    calc
      _ = (d*u*Real.exp (-a*u^2))*B v := by ring
      _ ≤ ((canonicalEdgeDensity u*canonicalHalfKernel u v)*Real.exp (-a*u^2)) *
          canonicalEdgeHeatWeight Φ (β-s) v := mul_le_mul hu' (hheat v hv) hb (hfac.trans hu')
      _ = _ := by unfold P canonicalEdgeHeatWeight; rw [he]; ring
  let Z := ∫ v in Icc (1 : ℝ) 2, B v
  let U := Real.exp (-a*3^2)/(2*a)
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hZ0 : 0 ≤ Z := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hv => canonical_edge_weight_nonneg Φ β (hV hv).le)
  have hbound : ENNReal.ofReal (U*(d*Z)) ≤ canonicalHalfHeat Φ s (β-s) := by
    change ENNReal.ofReal (U*(d*Z)) ≤ ∫⁻ v in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (P u v)
    calc
      _ = ∫⁻ v in Icc (1 : ℝ) 2, ENNReal.ofReal (U*(d*B v)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hB.const_mul d).const_mul U)
          ((ae_restrict_mem measurableSet_Icc).mono fun _ hv =>
            mul_nonneg hU0 (mul_nonneg hd (canonical_edge_weight_nonneg Φ β (hV hv).le))),
          integral_const_mul,integral_const_mul]
      _ ≤ ∫⁻ v in Icc (1 : ℝ) 2, ∫⁻ u in Ioi (3 : ℝ), ENNReal.ofReal (P u v) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
        have hwt : 0 ≤ d*B v := mul_nonneg hd (canonical_edge_weight_nonneg Φ β (hV hv).le)
        have hInt := hX.mul_const (d*B v)
        have hh : ENNReal.ofReal (U*(d*B v)) =
            ∫⁻ u in Ioi (3 : ℝ), ENNReal.ofReal ((u*Real.exp (-a*u^2))*(d*B v)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hInt
            ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu =>
              mul_nonneg (mul_nonneg (hU hu).le (Real.exp_pos _).le) hwt),
            integral_mul_const,canonical_gaussian_edge_tail a 3 ha]
        rw [hh]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact ENNReal.ofReal_le_ofReal (hpoint u v hu hv)
      _ ≤ _ := (lintegral_mono fun v => lintegral_mono_set hU).trans (lintegral_mono_set hV)
  refine (ENNReal.ofReal_le_ofReal ?_).trans hbound
  have hExp : Real.exp (-1) ≤ Real.exp (-a*3^2) := by
    apply Real.exp_le_exp.mpr
    have he : a ≤ 1/9 := by
      dsimp [a]
      apply (div_le_iff₀ (by positivity : 0 < 4*Φ)).2
      linarith
    linarith
  calc
    canonicalHalfHeatCollisionConstant β Φ / s =
        (Real.exp (-1)/(2*a))*(d*Z) := by
      unfold canonicalHalfHeatCollisionConstant a d Z B
      field_simp [hs.ne',hΦ.ne']
      ring
    _ ≤ U*(d*Z) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hExp (by positivity)) (mul_nonneg hd hZ0)

private theorem canonical_integral_inverse_square (δ b : ℝ) (hδ : 0 < δ) (hdb : δ ≤ b) :
    (∫ x in Icc δ b, (x⁻¹)^2) = 1/δ-1/b := by
  have hpos (x : ℝ) (hx : x ∈ uIcc δ b) : 0 < x := by
    rw [uIcc_of_le hdb] at hx
    exact hδ.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ uIcc δ b) : HasDerivAt (fun y : ℝ => -y⁻¹) ((x⁻¹)^2) x := by
    simpa only [neg_neg,inv_pow] using (hasDerivAt_inv (hpos x hx).ne').neg
  have hc : ContinuousOn (fun x : ℝ => (x⁻¹)^2) (uIcc δ b) :=
    (continuousOn_id.inv₀ (fun x hx => (hpos x hx).ne')).pow 2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hdb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [one_div]
  ring

/-- The collision estimate is integrated only after a positive
separation cutoff has been fixed. -/
theorem canonical_half_heat_separated_collision_lower (β Φ δ : ℝ) (hβ : 0 < β) (hΦ : 0 < Φ)
    (hδ : 0 < δ) (hδ₀ : δ ≤ min (β/2) (4*Φ/9)) :
    let b := min (β/2) (4*Φ/9)
    let c := canonicalHalfHeatCollisionConstant β Φ
    ENNReal.ofReal (β*c^2/2*(1/δ-1/b)) ≤
      ∫⁻ s in Icc δ b, ENNReal.ofReal (β-s)*(canonicalHalfHeat Φ s (β-s))^2 := by
  let b := min (β/2) (4*Φ/9)
  let c := canonicalHalfHeatCollisionConstant β Φ
  let A := β*c^2/2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := (canonical_half_heat_collision_constant_pos β Φ hΦ).le
  have hX : IntegrableOn (fun s : ℝ => (s⁻¹)^2) (Icc δ b) := by
    have hcont : ContinuousOn (fun s : ℝ => (s⁻¹)^2) (Icc δ b) :=
      (continuousOn_id.inv₀ (fun s hs => (hδ.trans_le hs.1).ne')).pow 2
    exact hcont.integrableOn_compact isCompact_Icc
  have hprice : ENNReal.ofReal (A*(1/δ-1/b)) =
      ∫⁻ s in Icc δ b, ENNReal.ofReal (A*(s⁻¹)^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hX.const_mul A)
      (Eventually.of_forall fun _ => mul_nonneg hA (sq_nonneg _)),
      integral_const_mul,canonical_integral_inverse_square δ b hδ hδ₀]
  change ENNReal.ofReal (A*(1/δ-1/b)) ≤ _
  rw [hprice]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hs0 : 0 < s := hδ.trans_le hs.1
  have hsβ : s ≤ β/2 := hs.2.trans (min_le_left _ _)
  have hsΦ : s ≤ 4*Φ/9 := hs.2.trans (min_le_right _ _)
  have hC := canonical_half_heat_collision_lower β Φ s hΦ hs0 hsΦ
  have he : A*(s⁻¹)^2 = (β/2)*(c/s)^2 := by unfold A; ring
  rw [he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (pow_le_pow_left' hC _)

#print axioms canonical_half_gamma_reflection
#print axioms canonical_half_kernel_gamma
#print axioms canonical_half_kernel_edge_tail
#print axioms canonical_half_heat_collision_constant_pos
#print axioms canonical_half_heat_collision_lower
#print axioms canonical_half_heat_separated_collision_lower

end SixBirdsBH.Replica
