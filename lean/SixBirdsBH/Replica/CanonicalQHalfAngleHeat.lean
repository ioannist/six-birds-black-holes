import SixBirdsBH.Replica.CanonicalQJointHeatMoments
import SixBirdsBH.Replica.CanonicalQWeightCalibration
import SixBirdsBH.Replica.CanonicalHalfMehlerCalibration
import SixBirdsBH.Replica.CanonicalHalfHeatKernelDivergence

/-! Fold the normalized circle measure in each spectral variable and
scale it to the original edge cutoff. -/
noncomputable section
open MeasureTheory Set AddCircle
open scoped ENNReal

namespace SixBirdsBH.Replica

abbrev CanonicalHalfAngle := AddCircle (2*Real.pi)

local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def canonicalQEdgeAngle (lam u : ℝ) : CanonicalHalfAngle := ↑(lam*u)

private abbrev edgeAngle := canonicalQEdgeAngle

private theorem edge_angle_surjective (lam : ℝ) (hlam : 0 < lam) :
    Function.Surjective (edgeAngle lam) := by
  intro θ
  obtain ⟨x,rfl⟩ := Quotient.exists_rep θ
  exact ⟨x/lam,by unfold edgeAngle canonicalQEdgeAngle; congr 1; field_simp⟩

private theorem edge_angle_neg (lam u : ℝ) : edgeAngle lam (-u) = -edgeAngle lam u := by
  unfold edgeAngle canonicalQEdgeAngle
  rw [mul_neg,AddCircle.coe_neg]

private theorem haar_scaled_even (lam : ℝ) (hlam : 0 < lam)
    (f : CanonicalHalfAngle → ℝ) (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    (∫ x, f x ∂haarAddCircle) = (lam/Real.pi)*(∫ u in Ioo 0 (Real.pi/lam), f (edgeAngle lam u)) := by
  let g (x : ℝ) := f (↑x : CanonicalHalfAngle)
  have hg : Continuous g := hf.comp (AddCircle.continuous_mk' _)
  have hneg : (∫ x in -Real.pi..0, g x) = ∫ x in (0 : ℝ)..Real.pi, g x := by
    have h := (intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)).symm
    simpa only [g,neg_zero,AddCircle.coe_neg,he] using h
  rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage _ (-Real.pi) f]
  change ((2*Real.pi)⁻¹ : ℝ) • (∫ x in -Real.pi..-Real.pi+2*Real.pi, g x) = _
  rw [show -Real.pi+2*Real.pi=Real.pi by ring,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-Real.pi) 0) (hg.intervalIntegrable 0 Real.pi),hneg]
  have hsub := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := Real.pi/lam) g lam
  rw [mul_zero,mul_div_cancel₀ _ hlam.ne'] at hsub
  rw [← hsub,intervalIntegral.integral_of_le (by positivity),← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simp only [smul_eq_mul,g,edgeAngle,canonicalQEdgeAngle]
  field_simp [Real.pi_ne_zero]
  ring

theorem canonical_q_bank_coordinate_at_angle (lam u : ℝ) :
    canonicalQBankCoordinate lam (edgeAngle lam u) =
      ((2*Real.cos (lam*u)/Real.sqrt (1-canonicalHeatQ lam) : ℝ) : ℂ) := by
  have h (k : ℤ) : fourier k (edgeAngle lam u) =
      Complex.exp (((lam*u*k : ℝ) : ℂ)*Complex.I) := by
    unfold edgeAngle canonicalQEdgeAngle
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  unfold canonicalQBankCoordinate canonicalCircleQPosition
  rw [h,h]
  push_cast
  simp only [mul_one,mul_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  congr 1
  ring

private theorem q_factor_even (lam a t : ℝ) (n : ℕ) :
    canonicalQFactorModSq lam a (-t) n = canonicalQFactorModSq lam a t n := by
  simp [canonicalQFactorModSq,mul_neg,Real.cos_neg,Real.sin_neg]

private theorem q_density_even (lam u : ℝ) :
    canonicalQEdgeProbabilityDensity lam (-u) = canonicalQEdgeProbabilityDensity lam u := by
  have h : (2*(-u) : ℝ) = -(2*u) := by ring
  simp only [canonicalQEdgeProbabilityDensity,h,q_factor_even]

private theorem q_half_mehler_neg_left (lam u v : ℝ) :
    canonicalQHalfMehler lam (-u) v = canonicalQHalfMehler lam u v := by
  simp only [canonicalQHalfMehler,show -u+v=-(u-v) by ring,show -u-v=-(u+v) by ring,q_factor_even]
  rw [mul_comm]

private theorem q_half_mehler_neg_right (lam u v : ℝ) :
    canonicalQHalfMehler lam u (-v) = canonicalQHalfMehler lam u v := by
  simp only [canonicalQHalfMehler,show u+(-v)=u-v by ring,show u-(-v)=u+v by ring]
  rw [mul_comm]

/-- Physical one-bank energy on the circle, in the unshifted band. -/
def canonicalQHalfAngleEnergy (lam Φ : ℝ) (x : CanonicalHalfAngle) : ℝ :=
  (2*Φ*lam^2)⁻¹ - (Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2))*(canonicalQBankCoordinate lam x).re

theorem canonical_q_half_angle_energy (lam Φ u : ℝ) (hlam : 0 < lam) (hΦ : 0 < Φ) :
    canonicalQHalfAngleEnergy lam Φ (edgeAngle lam u) = canonicalQEdgeEnergy lam Φ u := by
  have hr : 0 < Real.sqrt (1-canonicalHeatQ lam) := by
    apply Real.sqrt_pos_of_pos
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold canonicalQHalfAngleEnergy canonicalQEdgeEnergy
  rw [canonical_q_bank_coordinate_at_angle,Complex.ofReal_re]
  field_simp [hlam.ne',hΦ.ne',hr.ne']
  ring

def canonicalQHalfCircleIntegrand (lam Φ s t : ℝ) (p : CanonicalQBankPair (2*Real.pi)) : ℝ :=
  (canonicalQBankPairWeight lam ((canonicalHeatQ lam)^(1/2 : ℝ)) p).re *
    Real.exp (-s * canonicalQHalfAngleEnergy lam Φ p.1) *
    Real.exp (-t * canonicalQHalfAngleEnergy lam Φ p.2)

def canonicalQHalfCircleHeat (lam Φ s t : ℝ) : ℝ :=
  ∫ p, canonicalQHalfCircleIntegrand lam Φ s t p ∂canonicalQBankPairMeasure

theorem canonical_q_bank_coordinate_real (lam : ℝ) (hlam : 0 < lam) (x : CanonicalHalfAngle) :
    canonicalQBankCoordinate lam x = ((canonicalQBankCoordinate lam x).re : ℂ) := by
  obtain ⟨u,rfl⟩ := edge_angle_surjective lam hlam x
  rw [canonical_q_bank_coordinate_at_angle,Complex.ofReal_re]

private theorem half_pair_weight_at_angles (lam u v : ℝ) (hlam : 0 < lam) :
    canonicalQBankPairWeight lam ((canonicalHeatQ lam)^(1/2 : ℝ)) (edgeAngle lam u,edgeAngle lam v) =
      (((Real.pi/lam)^2 * canonicalQEdgeProbabilityDensity lam u *
        canonicalQEdgeProbabilityDensity lam v * canonicalQHalfMehler lam u v : ℝ) : ℂ) := by
  unfold canonicalQBankPairWeight edgeAngle canonicalQEdgeAngle
  rw [canonical_q_circle_weight_at_scaled_angle lam u hlam,canonical_q_circle_weight_at_scaled_angle lam v hlam,
    canonical_q_circle_half_mehler_calibration lam u v hlam]
  push_cast
  ring

theorem canonical_q_half_pair_weight_real (lam : ℝ) (hlam : 0 < lam)
    (p : CanonicalQBankPair (2*Real.pi)) :
    let w := canonicalQBankPairWeight lam ((canonicalHeatQ lam)^(1/2 : ℝ)) p
    w = (w.re : ℂ) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,rfl⟩ := edge_angle_surjective lam hlam x
  obtain ⟨v,rfl⟩ := edge_angle_surjective lam hlam y
  dsimp only
  rw [half_pair_weight_at_angles lam u v hlam,Complex.ofReal_re]

private theorem half_circle_integrand_continuous (lam Φ s t : ℝ) (hlam : 0 < lam) :
    Continuous (canonicalQHalfCircleIntegrand lam Φ s t) := by
  have hq : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hW := canonical_q_bank_pair_weight_continuous (T := 2*Real.pi) lam ((canonicalHeatQ lam)^(1/2 : ℝ)) hlam
    (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_lt_one (Real.exp_pos _).le hq (by norm_num))
  have hE : Continuous (canonicalQHalfAngleEnergy lam Φ) := continuous_const.sub
    (continuous_const.mul (Complex.continuous_re.comp (canonical_q_bank_coordinate_continuous lam)))
  exact (((Complex.continuous_re.comp hW).mul ((continuous_const.mul (hE.comp continuous_fst)).rexp)).mul
    ((continuous_const.mul (hE.comp continuous_snd)).rexp))

private theorem edge_factor_pos (lam : ℝ) (hlam : 0 < lam) : 0 < canonicalHeatEdgeFactor lam := by
  have hp := (canonical_heat_pochhammer_range lam hlam).1
  have hq : 0 < 1-canonicalHeatQ lam := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold canonicalHeatEdgeFactor
  positivity

private theorem half_circle_integrand_at_angles (lam Φ s t u v : ℝ) (hlam : 0 < lam) (hΦ : 0 < Φ) :
    canonicalQHalfCircleIntegrand lam Φ s t (edgeAngle lam u,edgeAngle lam v) =
      (Real.pi/lam)^2 * (lam*canonicalHeatEdgeFactor lam) *
        (canonicalQEdgeDensity lam u * Real.exp (-s * canonicalQEdgeEnergy lam Φ u) *
          canonicalQHalfKernel lam u v * (canonicalQEdgeDensity lam v * Real.exp (-t * canonicalQEdgeEnergy lam Φ v))) := by
  have hb := edge_factor_pos lam hlam
  unfold canonicalQHalfCircleIntegrand
  rw [half_pair_weight_at_angles lam u v hlam,Complex.ofReal_re,
    canonical_q_half_angle_energy lam Φ u hlam hΦ,canonical_q_half_angle_energy lam Φ v hlam hΦ,
    canonical_q_edge_density_calibration lam u hlam,canonical_q_edge_density_calibration lam v hlam,
    canonical_q_half_mehler_calibration lam u v hlam]
  field_simp [hlam.ne',hb.ne']

private theorem half_circle_integrand_even (lam Φ s t : ℝ) (hlam : 0 < lam) (hΦ : 0 < Φ) :
    (∀ x y, canonicalQHalfCircleIntegrand lam Φ s t (-x,y) = canonicalQHalfCircleIntegrand lam Φ s t (x,y)) ∧
    (∀ x y, canonicalQHalfCircleIntegrand lam Φ s t (x,-y) = canonicalQHalfCircleIntegrand lam Φ s t (x,y)) := by
  have hE (u : ℝ) : canonicalQEdgeEnergy lam Φ (-u) = canonicalQEdgeEnergy lam Φ u := by
    simp [canonicalQEdgeEnergy,mul_neg,Real.cos_neg]
  constructor
  · intro x y
    obtain ⟨u,rfl⟩ := edge_angle_surjective lam hlam x
    obtain ⟨v,rfl⟩ := edge_angle_surjective lam hlam y
    simp only [← edge_angle_neg,canonicalQHalfCircleIntegrand,half_pair_weight_at_angles _ _ _ hlam,
      Complex.ofReal_re,q_density_even,q_half_mehler_neg_left,canonical_q_half_angle_energy _ _ _ hlam hΦ,hE]
  · intro x y
    obtain ⟨u,rfl⟩ := edge_angle_surjective lam hlam x
    obtain ⟨v,rfl⟩ := edge_angle_surjective lam hlam y
    simp only [← edge_angle_neg,canonicalQHalfCircleIntegrand,half_pair_weight_at_angles _ _ _ hlam,
      Complex.ofReal_re,q_density_even,q_half_mehler_neg_right,canonical_q_half_angle_energy _ _ _ hlam hΦ,hE]

theorem canonical_q_half_circle_heat_nonneg (lam Φ s t : ℝ) (hlam : 0 < lam) (hΦ : 0 < Φ) :
    0 ≤ canonicalQHalfCircleHeat lam Φ s t := by
  apply integral_nonneg
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := edge_angle_surjective lam hlam x
  obtain ⟨v,rfl⟩ := edge_angle_surjective lam hlam y
  rw [half_circle_integrand_at_angles lam Φ s t u v hlam hΦ]
  have hb := edge_factor_pos lam hlam
  unfold canonicalQEdgeDensity canonicalQHalfKernel canonicalQGammaModSq
  positivity

/-- The normalized circle probability heat carries exactly one factor
`lam * B_lam` when returned to the physical half-angle edge integral. -/
theorem canonical_q_half_circle_heat_calibration (lam Φ s t : ℝ) (hlam : 0 < lam) (hΦ : 0 < Φ) :
    ENNReal.ofReal (canonicalQHalfCircleHeat lam Φ s t) =
      ENNReal.ofReal (lam*canonicalHeatEdgeFactor lam) * canonicalQHalfHeat lam Φ s t := by
  let F := canonicalQHalfCircleIntegrand lam Φ s t
  let α := lam/Real.pi
  let B := lam*canonicalHeatEdgeFactor lam
  let J := Ioo 0 (Real.pi/lam)
  let ν := (volume : Measure ℝ).restrict J
  let μ : Measure CanonicalHalfAngle := haarAddCircle
  have hF : Continuous F := half_circle_integrand_continuous lam Φ s t hlam
  have hFint := hF.integrable_of_hasCompactSupport (μ := μ.prod μ) (HasCompactSupport.of_compactSpace _)
  obtain ⟨hleft,hright⟩ := half_circle_integrand_even lam Φ s t hlam hΦ
  have hG : Continuous (fun y => ∫ x, F (x,y) ∂μ) := by
    simpa only [Measure.restrict_univ,Function.uncurry_def] using
      (continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun y x => F (x,y)) (hF.comp continuous_swap) (s := Set.univ) isCompact_univ)
  have hGneg (y : CanonicalHalfAngle) : (∫ x, F (x,-y) ∂μ) = ∫ x, F (x,y) ∂μ := by simp only [F,hright]
  have hfold : canonicalQHalfCircleHeat lam Φ s t =
      α^2 * ∫ v, ∫ u, F (edgeAngle lam u,edgeAngle lam v) ∂ν ∂ν := by
    change (∫ p, F p ∂μ.prod μ) = _
    rw [integral_prod_symm _ hFint,haar_scaled_even lam hlam _ hG hGneg]
    have hinner (v : ℝ) : (∫ x, F (x,edgeAngle lam v) ∂μ) =
        α * ∫ u, F (edgeAngle lam u,edgeAngle lam v) ∂ν :=
      haar_scaled_even lam hlam _ (hF.comp (continuous_id.prodMk continuous_const))
        (fun x => hleft x (edgeAngle lam v))
    simp_rw [hinner,integral_const_mul]
    change α*(α*_) = α^2*_
    ring
  let G (p : ℝ × ℝ) := canonicalQEdgeDensity lam p.1 * Real.exp (-s * canonicalQEdgeEnergy lam Φ p.1) *
    canonicalQHalfKernel lam p.1 p.2 * (canonicalQEdgeDensity lam p.2 * Real.exp (-t * canonicalQEdgeEnergy lam Φ p.2))
  let C := (Real.pi/lam)^2*B
  have hB : 0 < B := mul_pos hlam (edge_factor_pos lam hlam)
  have hC : 0 < C := mul_pos (pow_pos (div_pos Real.pi_pos hlam) _) hB
  have hscale (u v : ℝ) : F (edgeAngle lam u,edgeAngle lam v) = C*G (u,v) :=
    half_circle_integrand_at_angles lam Φ s t u v hlam hΦ
  have hcont : Continuous G := by
    have hA : Continuous (edgeAngle lam) :=
      (AddCircle.continuous_mk' _).comp (continuous_const.mul continuous_id)
    have h : G = fun p => F (edgeAngle lam p.1,edgeAngle lam p.2)/C := by
      funext p
      rw [hscale,mul_comm, mul_div_cancel_right₀ _ hC.ne']
    rw [h]
    exact (hF.comp ((hA.comp continuous_fst).prodMk (hA.comp continuous_snd))).div_const _
  have hpos (p : ℝ × ℝ) : 0 ≤ G p := by
    unfold G canonicalQEdgeDensity canonicalQHalfKernel canonicalQGammaModSq
    positivity
  have hGint : Integrable G (ν.prod ν) := by
    unfold ν
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [hfold]
  simp_rw [hscale,integral_const_mul]
  have hcoef : α^2*C = B := by unfold α C; field_simp [Real.pi_ne_zero,hlam.ne']
  rw [← mul_assoc,hcoef,← integral_prod_symm _ hGint,ENNReal.ofReal_mul hB.le,
    ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall hpos),
    lintegral_prod_symm' (fun p => ENNReal.ofReal (G p)) (ENNReal.measurable_ofReal.comp hcont.measurable),
    canonical_q_half_heat_cutoff]

#print axioms haar_scaled_even
#print axioms canonical_q_bank_coordinate_at_angle
#print axioms canonical_q_half_angle_energy
#print axioms canonical_q_bank_coordinate_real
#print axioms canonical_q_half_pair_weight_real
#print axioms canonical_q_half_circle_heat_nonneg
#print axioms canonical_q_half_circle_heat_calibration

end SixBirdsBH.Replica
