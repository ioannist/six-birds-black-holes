import SixBirdsBH.Replica.Gravitational.FullLeadResonantCoordinate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℝ} (d : Gap)

theorem shift_integral (hr : 0 < r) (f : ℝ → H) :
    (∫ y, f y) = ∫ q, width r • f (nu d r q) := by
  have hw := width_pos hr
  rw [integral_smul]
  unfold nu
  rw [Measure.integral_comp_mul_left (fun x => f (d.val+x)),
    integral_add_left_eq_self,abs_inv,abs_of_pos hw,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]

omit [NormedSpace ℝ H] in
theorem shift_mem (hr : 0 < r) (f : ℝ → H) :
    Integrable (fun q => f (nu d r q)) ↔ Integrable f := by
  unfold nu
  rw [integrable_comp_mul_left_iff (fun x => f (d.val+x)) (width_pos hr).ne']
  have hi := integrable_map_equiv (μ := volume) (MeasurableEquiv.addLeft d.val) f
  change Integrable f (Measure.map (fun x => d.val + x) volume) ↔ _ at hi
  rw [map_add_left_eq_self] at hi
  exact hi.symm

def image (r : ℝ) (z : ℝ → ℂ) :=
  (d.band high).indicator (fun y => (√(width r))⁻¹ • z ((y-d.val)/width r))

theorem image_on (hr : 0 < r) (z : ℝ → ℂ) (q : ℝ) :
    image d r z (nu d r q) = (√(width r))⁻¹ • (supportAt d r).indicator z q := by
  have he : (nu d r q-d.val)/width r = q := by
    rw [nu,add_sub_cancel_left,mul_div_cancel_left₀ _ (width_pos hr).ne']
  by_cases h : q ∈ supportAt d r
  · rw [image,indicator_of_mem (show nu d r q ∈ d.band high from h),indicator_of_mem h,he]
  · rw [image,indicator_of_notMem (show nu d r q ∉ d.band high from h),indicator_of_notMem h,smul_zero]

theorem image_power (hr : 0 < r) (z : ℝ → ℂ) (q : ℝ) :
    width r * ‖image d r z (nu d r q)‖^2 =
      (supportAt d r).indicator (fun y => ‖z y‖^2) q := by
  have hw := width_pos hr
  rw [image_on d hr,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,
    inv_pow,Real.sq_sqrt hw.le,← mul_assoc,mul_inv_cancel₀ hw.ne',one_mul]
  by_cases h : q ∈ supportAt d r <;> simp [h]

theorem image_mem (hr : 0 < r) {z : ℝ → ℂ} (hz : MemLp z 2) (hmz : Measurable z) :
    MemLp (image d r z) 2 := by
  have hc : Integrable (fun y => ‖z y‖^2) :=
    (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have hm : Integrable (fun y => ‖image d r z y‖^2) := by
    rw [← shift_mem d hr]
    rw [← integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (width_pos hr).ne')]
    simp_rw [image_power d hr]
    exact hc.indicator (support_meas d r)
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr hm
  exact (Measurable.indicator (measurable_const.smul (hmz.comp (by fun_prop :
    Measurable fun y => (y-d.val)/width r))) (d.interior high).1.measurableSet).aestronglyMeasurable
end Flow

#print axioms Flow.shift_integral
#print axioms Flow.shift_mem
#print axioms Flow.image_on
#print axioms Flow.image_power
#print axioms Flow.image_mem
end SixBirdsBH.Replica.Gravitational.FullLead
