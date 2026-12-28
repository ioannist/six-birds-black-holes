import SixBirdsBH.Replica.CanonicalQHalfAngleHeat
import SixBirdsBH.Replica.Gravitational.ThermalUVAngle
import SixBirdsBH.Replica.Gravitational.FrozenKernel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set AddCircle SourceLimit BohrThermalEmissionContinuumReturn
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable {l : ℝ} (h : 0 < l)

private abbrev edgeAngle := canonicalQEdgeAngle
theorem angle_surjective (lam : ℝ) (hlam : 0 < lam) :
    Function.Surjective (edgeAngle lam) := by
  intro θ
  obtain ⟨x,rfl⟩ := Quotient.exists_rep θ
  exact ⟨x/lam,by unfold edgeAngle canonicalQEdgeAngle; congr 1; field_simp⟩

theorem angle_neg (lam u : ℝ) : edgeAngle lam (-u) = -edgeAngle lam u := by
  unfold edgeAngle canonicalQEdgeAngle
  rw [mul_neg,AddCircle.coe_neg]

theorem haar_fold (lam : ℝ) (hlam : 0 < lam)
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

private theorem q_factor_even (lam a t : ℝ) (n : ℕ) :
    canonicalQFactorModSq lam a (-t) n = canonicalQFactorModSq lam a t n := by
  simp [canonicalQFactorModSq,mul_neg,Real.cos_neg,Real.sin_neg]

private theorem q_density_even (lam u : ℝ) :
    canonicalQEdgeProbabilityDensity lam (-u) = canonicalQEdgeProbabilityDensity lam u := by
  have h : (2*(-u) : ℝ) = -(2*u) := by ring
  simp only [canonicalQEdgeProbabilityDensity,h,q_factor_even]

def coord (θ : CanonicalHalfAngle) : Cell l :=
  ⟨(canonicalQBankCoordinate l θ).re, abs_le.mp ((Complex.abs_re_le_norm _).trans
    (canonical_q_bank_coordinate_norm l h θ))⟩

theorem coord_cont : Continuous (coord h) :=
  Continuous.subtype_mk (Complex.continuous_re.comp (canonical_q_bank_coordinate_continuous l)) _

theorem coord_angle (u : ℝ) : coord h (canonicalQEdgeAngle l u) = bohrRawQAngleMap l u := by
  apply Subtype.ext
  change (canonicalQBankCoordinate l (canonicalQEdgeAngle l u)).re =
    bohrRawRadius l * Real.cos (l*u)
  rw [canonical_q_bank_coordinate_at_angle,Complex.ofReal_re,bohrRawRadius]
  ring

theorem coord_cast (θ : CanonicalHalfAngle) :
    ((coord h θ).val : ℂ) = canonicalQBankCoordinate l θ :=
  (canonical_q_bank_coordinate_real l h θ).symm

def wgt (l : ℝ) (θ : CanonicalHalfAngle) : ℝ := (canonicalQCircleWeight l θ).re

include h in
theorem wgt_cast (θ : CanonicalHalfAngle) :
    (wgt l θ : ℂ) = canonicalQCircleWeight l θ := by
  obtain ⟨u,rfl⟩ := angle_surjective l h θ
  rw [wgt,edgeAngle,canonicalQEdgeAngle,canonical_q_circle_weight_at_scaled_angle _ _ h,Complex.ofReal_re]

include h in
theorem wgt_cont : Continuous (wgt l) :=
  Complex.continuous_re.comp (canonical_q_circle_weight_continuous l h)

include h in
theorem fold {f : Cell l → ℝ} (hf : Continuous f) :
    (∫ θ, wgt l θ * f (coord h θ) ∂haarAddCircle) =
      ∫ x, f x ∂bohrRawQProbabilityMeasure l := by
  have hw (u : ℝ) : wgt l (canonicalQEdgeAngle l u) =
      Real.pi/l * canonicalQEdgeProbabilityDensity l u := by
    rw [wgt,canonicalQEdgeAngle,canonical_q_circle_weight_at_scaled_angle _ _ h,Complex.ofReal_re]
  have he (θ : CanonicalHalfAngle) :
      wgt l (-θ) * f (coord h (-θ)) = wgt l θ * f (coord h θ) := by
    obtain ⟨u,rfl⟩ := angle_surjective l h θ
    rw [← angle_neg,edgeAngle,hw,hw,q_density_even,coord_angle,coord_angle]
    congr 2
    exact Subtype.ext (by simp [bohrRawQAngleMap,mul_neg,Real.cos_neg])
  rw [haar_fold l h (fun θ => wgt l θ * f (coord h θ)) ((wgt_cont h).mul (hf.comp (coord_cont h))) he,
    ThermalUV.angle_integral h hf.measurable,←integral_const_mul,←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only [edgeAngle]
  rw [hw,coord_angle,canonical_q_edge_density_calibration l u h]
  field_simp [Real.pi_ne_zero]

#print axioms fold
#print axioms angle_surjective
#print axioms angle_neg
#print axioms haar_fold
#print axioms coord_cont
#print axioms coord_angle
#print axioms coord_cast
#print axioms wgt_cast
#print axioms wgt_cont
end SixBirdsBH.Replica.Gravitational.Pinch
