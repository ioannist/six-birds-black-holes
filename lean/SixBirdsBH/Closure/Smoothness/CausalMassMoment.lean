import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Exact numerical margins for the causal mass-moment continuation argument.

The analytic argument must supply the kernel norm, its ray-moment inequality,
the source moment, and the geometric return. These declarations prove their
uniform scalar margins; they do not mechanize the PDE, establish exterior
trace applicability, or turn sampled profiles into a continuum enclosure.
In particular this module is not an actual nominal H=4 existence theorem.
-/
noncomputable section
set_option autoImplicit false

namespace SixBirdsBH.Closure.Smoothness.CausalMassMoment

/-- Kernel envelope on the entire fixed interior tube. The factor 8 includes
the bounds |r_P|≤1, |r_V|≤4, |d|≤4 and the causal triangular area. -/
def kernelEnvelope (alpha horizon : ℝ) : ℝ :=
  8 * alpha * (11 / 4 : ℝ) ^ 2 * horizon ^ 2

/-- Uniform in alpha and the resolved clock; no grid or point selection. -/
theorem kernel_envelope_margin {alpha horizon : ℝ}
    (ha : 0 ≤ alpha) (haMax : alpha ≤ 1 / 288)
    (hH : 0 ≤ horizon) (hHMax : horizon ≤ 37 / 50) :
    kernelEnvelope alpha horizon ≤ (165649 / 1440000 : ℝ) ∧
      (165649 / 1440000 : ℝ) < 1 / 8 := by
  have hHsq : horizon ^ 2 ≤ (37 / 50 : ℝ) ^ 2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hHsq
    (show 0 ≤ 8 * alpha * (11 / 4 : ℝ) ^ 2 by positivity)
  constructor
  · unfold kernelEnvelope
    nlinarith
  · norm_num

/-- The ray-integrated mass uses 1-q, not the pointwise sign denominator. -/
theorem ray_moment_bound {moment source q : ℝ}
    (hm : 0 ≤ moment) (hq : q ≤ 1 / 8)
    (hsolve : moment ≤ (11 / 2 : ℝ) * source + q * moment) :
    moment ≤ (44 / 7 : ℝ) * source := by
  have hqm := mul_le_mul_of_nonneg_right hq hm
  nlinarith

/-- A historical envelope is stated without division by the source, so the
zero-source classical case does not create an undefined ratio. This scalar
bound is consumed only after the analytic envelope has been established. -/
theorem sign_feedback_margin {q history : ℝ}
    (hq : 0 ≤ q) (hqMax : q ≤ 1 / 8) (hHistory : history ≤ 2) :
    0 < 1 - 2 * q ∧ 2 * q * history / (1 - 2 * q) ≤ (2 / 3 : ℝ) := by
  have hden : 0 < 1 - 2 * q := by linarith
  refine ⟨hden, (div_le_iff₀ hden).2 ?_⟩
  have hnum := mul_le_mul_of_nonneg_left hHistory
    (show 0 ≤ 2 * q by positivity)
  nlinarith

/-- Exact strict bootstrap margins for EVERY admitted source moment and
boundary lapse price. The PDE estimates returning these scalar prices to
actual geometry remain a separate analytic argument. -/
theorem interior_bootstrap_margins {moment source boundary q : ℝ}
    (hm : 0 ≤ moment) (hq : q ≤ 1 / 8)
    (hsource : source ≤ 1 / 60) (hboundary : boundary ≤ 1 / 100)
    (hsolve : moment ≤ (11 / 2 : ℝ) * source + q * moment) :
    moment ≤ (11 / 105 : ℝ) ∧
    (5 / 6 : ℝ) + 11 / 8 * moment ≤ (821 / 840 : ℝ) ∧
    2 * boundary + (37 / 50 : ℝ) * (11 / 4 : ℝ) * moment ≤
      (4897 / 21000 : ℝ) ∧
    (821 / 840 : ℝ) < 1 ∧ (4897 / 21000 : ℝ) < 1 / 2 := by
  have hmass := ray_moment_bound hm hq hsolve
  have hmoment : moment ≤ (11 / 105 : ℝ) := by linarith
  refine ⟨hmoment, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · norm_num
  · norm_num

/-- The actual open source-budget region of the analytic bootstrap. The
earlier `boundary ≤ 1/100` rectangle is only one sufficient corollary; it
is not an accuracy requirement of the original continuation problem. -/
theorem interior_admission_region {moment source boundary q : ℝ}
    (hm : 0 ≤ moment) (hq : q ≤ 1 / 8)
    (hsolve : moment ≤ (11 / 2 : ℝ) * source + q * moment)
    (hRadiusPrice : (5 / 6 : ℝ) + 121 / 14 * source < 1)
    (hLapsePrice : 2 * boundary + (4477 / 350 : ℝ) * source < 1 / 2) :
    moment ≤ (44 / 7 : ℝ) * source ∧
    (5 / 6 : ℝ) + 11 / 8 * moment < 1 ∧
    2 * boundary + (37 / 50 : ℝ) * (11 / 4 : ℝ) * moment < 1 / 2 := by
  have hmass := ray_moment_bound hm hq hsolve
  refine ⟨hmass, ?_, ?_⟩ <;> linarith

/-- A wider transparent rectangle in the SAME fixed tube. This does not
retroactively change any frozen diagnostic's declared acceptance gate. -/
theorem interior_wide_boundary_margins {moment source boundary q : ℝ}
    (hm : 0 ≤ moment) (hq : q ≤ 1 / 8)
    (hsource : source ≤ 1 / 60) (hboundary : boundary ≤ 1 / 8)
    (hsolve : moment ≤ (11 / 2 : ℝ) * source + q * moment) :
    (5 / 6 : ℝ) + 11 / 8 * moment ≤ (821 / 840 : ℝ) ∧
    2 * boundary + (37 / 50 : ℝ) * (11 / 4 : ℝ) * moment ≤
      (9727 / 21000 : ℝ) ∧
    (821 / 840 : ℝ) < 1 ∧ (9727 / 21000 : ℝ) < 1 / 2 := by
  have hmass := ray_moment_bound hm hq hsolve
  have hmoment : moment ≤ (11 / 105 : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · norm_num
  · norm_num

#print axioms kernel_envelope_margin
#print axioms ray_moment_bound
#print axioms sign_feedback_margin
#print axioms interior_bootstrap_margins
#print axioms interior_admission_region
#print axioms interior_wide_boundary_margins

end SixBirdsBH.Closure.Smoothness.CausalMassMoment
