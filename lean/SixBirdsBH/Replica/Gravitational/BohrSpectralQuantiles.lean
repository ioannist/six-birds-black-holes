import SixBirdsBH.Replica.Gravitational.BohrExteriorEquilibrium
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Classical locations in the original raw spectral coordinate. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles
open MeasureTheory Set BohrThermalEmissionContinuumReturn
open scoped Topology

private theorem radius_pos {lam : ℝ} (hl : 0 < lam) : 0 < bohrRawRadius lam :=
  (bohr_raw_radius_lt_wall hl).1

private theorem density_cont {lam : ℝ} (hl : 0 < lam) : Continuous (bohrRawQDensity lam) := by
  unfold bohrRawQDensity
  exact ((bohr_raw_q_profile_smooth hl).continuous.mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _

/-- Substitution on the original raw density with both endpoints retained.
This applies also to the logarithmic test at points in the support. -/
theorem angle_integral {lam : ℝ} (hl : 0 < lam) (F : ℝ → ℝ) :
    (∫ x, F x * bohrRawQDensity lam x) =
    ∫ u in Ioo 0 (Real.pi/lam),
      F (bohrRawRadius lam * Real.cos (lam*u)) * canonicalQEdgeProbabilityDensity lam u := by
  let a := bohrRawRadius lam
  let b := Real.pi / lam
  let v (u : ℝ) := a * Real.cos (lam*u)
  have ha : 0 < a := radius_pos hl
  have hb : 0 < b := div_pos Real.pi_pos hl
  have hv (u : ℝ) : HasDerivAt v (-(a*lam*Real.sin (lam*u))) u := by
    convert (((Real.hasDerivAt_cos (lam*u)).comp u ((hasDerivAt_id u).const_mul lam)).const_mul a) using 1
    simp
    ring
  have ht (u : ℝ) (hu : u ∈ Icc 0 b) : lam*u ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hl.le hu.1,(le_div_iff₀' hl).mp hu.2⟩
  have hanti : StrictAntiOn v (Icc 0 b) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left (Real.strictAntiOn_cos (ht x hx) (ht y hy) (mul_lt_mul_of_pos_left hxy hl)) ha
  have hc : Continuous v := by unfold v; fun_prop
  have him := hc.continuousOn.image_Icc_of_antitoneOn hb.le hanti.antitoneOn
  have hbv : v b = -a := by simp [v,b,mul_div_cancel₀ _ hl.ne']
  have hz : v 0 = a := by simp [v]
  rw [hbv,hz] at him
  have hsubset : (∫ x in Icc (-a) a, F x * bohrRawQDensity lam x) = ∫ x, F x * bohrRawQDensity lam x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(bohr_raw_q_density_support hl).2 (le_of_not_ge (fun h => hx (abs_le.mp h))),mul_zero]
  rw [← hsubset,← him,integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun u _ => (hv u).hasDerivWithinAt) hanti.injOn]
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0:ℝ) b =ᵐ[volume] Icc 0 b)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hu' := ht u (Ioo_subset_Icc_self hu)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu'.1 hu'.2
  change |-(a*lam*Real.sin (lam*u))| • (F (v u)*bohrRawQDensity lam (v u)) = F (v u)*_
  rw [abs_neg,abs_of_nonneg (by positivity),smul_eq_mul,← bohr_raw_q_density_angle_pullback lam u hl hu'.1 hu'.2]
  dsimp [v,a]
  ring

theorem raw_mass {lam : ℝ} (hl : 0 < lam) : (∫ x, bohrRawQDensity lam x) = 1 := by
  simpa using (angle_integral hl (fun _ => 1)).trans
    (by simpa using canonical_q_edge_density_integral_eq_one hl)

def cumulative (lam x : ℝ) := ∫ y in -(bohrRawRadius lam)..x, bohrRawQDensity lam y

theorem cumulative_geometry {lam : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    Continuous (cumulative lam) ∧ StrictMonoOn (cumulative lam) (Icc (-a) a) ∧
      cumulative lam (-a) = 0 ∧ cumulative lam a = 1 := by
  intro a
  have hc := density_cont hl
  have hi := hc.intervalIntegrable (μ:=volume)
  have ha : 0 < a := radius_pos hl
  refine ⟨intervalIntegral.continuous_primitive hi _, ?_, by simp [cumulative,a], ?_⟩
  · intro x hx y hy hxy
    apply sub_pos.mp
    rw [cumulative,cumulative,intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _) (fun z hz =>
      (bohr_raw_q_density_support hl).1.mpr (abs_lt.mpr ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩)) hxy
  · unfold cumulative
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a),Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-a) a) (f:=bohrRawQDensity lam) ?_) (raw_mass hl)
    intro x hx
    exact (bohr_raw_q_density_support hl).2 (le_of_not_ge (fun h => hx (abs_le.mp h)))

/-- Includes p=0 and p=1. Uniqueness is on the physical compact support. -/
theorem quantile_unique {lam p : ℝ} (hl : 0 < lam) (hp : p ∈ Icc 0 1) :
    ∃! x, x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) ∧ cumulative lam x = p := by
  obtain ⟨hc,hm,hlo,hhi⟩ := cumulative_geometry hl
  have ha := radius_pos hl
  have he := hc.continuousOn.image_Icc_of_monotoneOn (by linarith : -bohrRawRadius lam ≤ bohrRawRadius lam) hm.monotoneOn
  rw [hlo,hhi] at he
  obtain ⟨x,hx,hxp⟩ := he.symm ▸ hp
  exact ⟨x, ⟨hx,hxp⟩, fun y hy => hm.injOn hy.1 hx (hy.2.trans hxp.symm)⟩

/-- Reflection reverses probability mass in the BEY coefficient-one chart.
The right-end quantile j/D becomes a left mass (D-j)/D. -/
theorem reflected_mass {lam x : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    let s := bohrRawQEdgeScale lam
    (∫ y in 0..s*(a-x), bohrReflectedQDensity lam y) = 1 - cumulative lam x := by
  intro a s
  have hs : 0 < s := (bohr_raw_q_reflected_edge hl).1
  let v (y : ℝ) := a-y/s
  have hv (y : ℝ) : HasDerivAt v (-(1/s)) y := by
    simpa [v] using ((hasDerivAt_id y).div_const s).const_sub a
  have hi := (density_cont hl).intervalIntegrable (μ:=volume)
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=s*(a-x))
    (fun y _ => hv y) (continuous_const.continuousOn) (density_cont hl)
  have h1 : v (s*(a-x)) = x := by dsimp [v]; field_simp; ring
  have hz : v 0 = a := by simp [v]
  rw [h1,hz] at h
  have hneg : (fun y => bohrRawQDensity lam (v y) * -(1/s)) =
      fun y => -bohrReflectedQDensity lam y := by
    funext y
    unfold bohrReflectedQDensity v
    dsimp [s,a]
    ring
  simp only [Function.comp_apply] at h
  rw [hneg,intervalIntegral.integral_neg,intervalIntegral.integral_symm x a] at h
  have hh := intervalIntegral.integral_interval_sub_left (hi (-a) a) (hi (-a) x)
  obtain ⟨_,_,_,ha⟩ := cumulative_geometry hl
  change (∫ y in -a..a, bohrRawQDensity lam y) = 1 at ha
  rw [ha] at hh
  exact (neg_inj.mp h).trans hh.symm

def quantile {lam p : ℝ} (hl : 0 < lam) (hp : p ∈ Icc 0 1) :=
  Classical.choose (quantile_unique hl hp).exists

theorem quantile_spec {lam p : ℝ} (hl : 0 < lam) (hp : p ∈ Icc 0 1) :
    |quantile hl hp| ≤ bohrRawRadius lam ∧ cumulative lam (quantile hl hp) = p := by
  have h := Classical.choose_spec (quantile_unique hl hp).exists
  exact ⟨abs_le.mpr h.1,h.2⟩

private theorem slot_mass {D : ℕ} (i : Fin D) : ((i.val+1:ℝ)/D) ∈ Icc 0 1 := by
  have hD : 0 < (D:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  constructor
  · positivity
  · apply (div_le_one hD).mpr
    exact_mod_cast i.isLt

def classicalLocation {lam : ℝ} (hl : 0 < lam) {D : ℕ} (i : Fin D) :=
  quantile hl (slot_mass i)

/-- The ascending array of the original quantiles, and the precise one-slot
offset when the same array is reversed at the soft edge. -/
theorem raw_locations {lam : ℝ} (hl : 0 < lam) {D : ℕ} (i : Fin D) :
    |classicalLocation hl i| ≤ bohrRawRadius lam ∧
    cumulative lam (classicalLocation hl i) = (i.val+1:ℝ)/D ∧
    (∫ y in 0..bohrRawQEdgeScale lam*(bohrRawRadius lam-classicalLocation hl i.rev),
      bohrReflectedQDensity lam y) = (i.val:ℝ)/D := by
  obtain ⟨hs,hp⟩ := quantile_spec hl (slot_mass i)
  refine ⟨hs,hp,?_⟩
  rw [reflected_mass hl,classicalLocation,(quantile_spec hl (slot_mass i.rev)).2]
  have hD : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hr : i.rev.val + (i.val+1) = D := by simp only [Fin.val_rev]; omega
  have hh : (i.rev.val:ℝ) + (i.val+1) = D := by exact_mod_cast hr
  field_simp
  linarith

open AddCircle Polynomial.Chebyshev
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

private def mode (lam : ℝ) (n : ℤ) (θ : CanonicalHalfAngle) :=
  (canonicalQCircleWeight lam θ * fourier n θ).re

private theorem mode_at (lam : ℝ) (hl : 0 < lam) (n : ℤ) (u : ℝ) :
    mode lam n (↑(lam*u) : CanonicalHalfAngle) =
    (Real.pi/lam)*canonicalQEdgeProbabilityDensity lam u * Real.cos (n*(lam*u)) := by
  have hx : fourier n (↑(lam*u) : CanonicalHalfAngle) =
      Complex.exp ((((n:ℝ)*(lam*u):ℝ):ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [mode,canonical_q_circle_weight_at_scaled_angle lam u hl,hx,
    Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

private theorem angular_even {lam : ℝ} (u : ℝ) :
    canonicalQEdgeProbabilityDensity lam (-u) = canonicalQEdgeProbabilityDensity lam u := by
  unfold canonicalQEdgeProbabilityDensity
  congr 1
  apply tprod_congr
  intro n
  simp [canonicalQFactorModSq, mul_neg, Real.cos_neg,Real.sin_neg]

def rawMode (lam : ℝ) (n : ℤ) (x : ℝ) := (T ℝ n).eval (x/bohrRawRadius lam)

/-- Every signed Chebyshev moment is the Fourier coefficient of the
already normalized circle law on this very raw coordinate. -/
theorem raw_mode_integral {lam : ℝ} (hl : 0 < lam) (n : ℤ) :
    (∫ x, rawMode lam n x * bohrRawQDensity lam x) =
    (∫ θ : CanonicalHalfAngle, canonicalQCircleWeight lam θ * fourier n θ ∂haarAddCircle).re := by
  let f := mode lam n
  let g (x : ℝ) := f (↑x : CanonicalHalfAngle)
  have hc := (canonical_q_circle_weight_continuous (T:=2*Real.pi) lam hl).mul (fourier n).continuous
  have hg : Continuous g := (Complex.continuous_re.comp hc).comp (AddCircle.continuous_mk' _)
  have intR : (∫ θ : CanonicalHalfAngle, f θ ∂haarAddCircle) =
      (∫ θ : CanonicalHalfAngle, canonicalQCircleWeight lam θ * fourier n θ ∂haarAddCircle).re :=
    Complex.reCLM.integral_comp_comm (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have gneg (x : ℝ) : g (-x) = g x := by
    have hu : lam*(x/lam) = x := mul_div_cancel₀ _ hl.ne'
    have hm := mode_at lam hl n (-(x/lam))
    simp only [mul_neg,hu,Real.cos_neg,angular_even] at hm
    have hpos := mode_at lam hl n (x/lam)
    rw [hu] at hpos
    exact hm.trans hpos.symm
  have hneg : (∫ x in -Real.pi..0, g x) = ∫ x in (0:ℝ)..Real.pi, g x := by
    simpa only [neg_zero,gneg] using
      (intervalIntegral.integral_comp_neg g (a:=0) (b:=Real.pi)).symm
  have fold : (∫ θ : CanonicalHalfAngle, f θ ∂haarAddCircle) =
      (lam/Real.pi)*(∫ u in Ioo 0 (Real.pi/lam), g (lam*u)) := by
    rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage _ (-Real.pi) f]
    change ((2*Real.pi)⁻¹:ℝ) • (∫ x in -Real.pi..-Real.pi+2*Real.pi, g x) = _
    rw [show -Real.pi+2*Real.pi=Real.pi by ring,← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ 0) (hg.intervalIntegrable 0 _),hneg]
    have hs := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=Real.pi/lam) g lam
    rw [mul_zero,mul_div_cancel₀ _ hl.ne'] at hs
    rw [← hs,intervalIntegral.integral_of_le (by positivity),← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simp only [smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    ring
  rw [← intR,fold, angle_integral hl]
  have eqn (u : ℝ) : g (lam*u) = (Real.pi/lam) *
      (rawMode lam n (bohrRawRadius lam * Real.cos (lam*u)) * canonicalQEdgeProbabilityDensity lam u) := by
    rw [show g (lam*u) = _ from mode_at lam hl n u]
    simp only [rawMode, mul_div_cancel_left₀ _ (radius_pos hl).ne', T_real_cos]
    ring
  simp_rw [eqn,integral_const_mul]
  rw [← mul_assoc,show lam/Real.pi*(Real.pi/lam) = 1 by field_simp,one_mul]

theorem even_moment {lam : ℝ} (hl : 0 < lam) (j : ℤ) :
    (∫ x, rawMode lam (-2*j) x * bohrRawQDensity lam x) =
      ((canonicalQJacobiAmplitude lam j - canonicalQJacobiAmplitude lam (j+1))/2).re := by
  rw [raw_mode_integral hl, canonical_q_circle_even_moment lam hl]

theorem odd_moment {lam : ℝ} (hl : 0 < lam) (j : ℤ) :
    (∫ x, rawMode lam (2*j+1) x * bohrRawQDensity lam x) = 0 := by
  rw [raw_mode_integral hl,canonical_q_circle_odd_moment lam hl,Complex.zero_re]

private theorem amplitude_nat (lam : ℝ) (k : ℕ) :
    canonicalQJacobiAmplitude lam k =
      (((-1:ℝ)^k*(canonicalHeatQ lam)^(k.choose 2) : ℝ):ℂ) := by
  have he : canonicalQJacobiExponent (k:ℤ) = ((k.choose 2 : ℕ):ℤ) := by
    simpa [canonicalQJacobiExponent] using (canonical_q_bilateral_exponent 0 k).symm
  simp [canonicalQJacobiAmplitude,he]

/-- Every coefficient of the selected matrix potential is the corresponding
moment of the original density, with its sign and normalization. -/
theorem potential_moment_expansion {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    bohrRawPotential (canonicalHeatQ lam) x =
    -∑' j : ℕ, (2 * (∫ y, rawMode lam (2*((j:ℤ)+1)) y * bohrRawQDensity lam y) /
      ((j:ℝ)+1)) * rawMode lam (2*((j:ℤ)+1)) x := by
  unfold bohrRawPotential
  congr 1
  apply tsum_congr
  intro j
  let k := j+1
  have h := even_moment hl (k:ℤ)
  have he : rawMode lam (-2*(k:ℤ)) = rawMode lam (2*(k:ℤ)) := by
    funext y
    simp [rawMode,neg_mul,T_neg]
  rw [he,show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by exact_mod_cast rfl,
    amplitude_nat,amplitude_nat] at h
  have hc : (k+1).choose 2 = k.choose 2 + k := by
    simpa [Nat.choose_one_right,add_comm] using Nat.choose_succ_succ k 1
  have hk : (k:ℤ) = (j:ℤ)+1 := by exact_mod_cast rfl
  rw [hk] at h
  rw [h]
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_ofNat (n:=2), ← Complex.ofReal_div,Complex.ofReal_re,
    hc,pow_add,pow_succ]
  unfold bohrRawPotentialTerm rawMode bohrRawWallScale bohrRawRadius
  dsimp [k]
  ring

#print axioms angle_integral
#print axioms raw_mass
#print axioms quantile_unique
#print axioms reflected_mass
#print axioms raw_locations
#print axioms even_moment
#print axioms odd_moment
#print axioms potential_moment_expansion

end SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles
