import SixBirdsBH.Singularity.RetirementSlowTaper
import SixBirdsBH.Closure.Smoothness.RetimedSaturated

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
namespace Wide
open Real
variable {b K a r : ℝ} {w : Clock} {p : Frozen}

variable (h : Wide p b) (hw : w.Fits)
include h
theorem enclosed_radial (a u : ℝ) (hr : b < r) (hc : ContinuousAt p.density r) :
    HasDerivAt (Readout.enclosed p b a w u)
      (w.lam u * (share b a w u r * p.density r)) r := by
  let G := Shield.edited p b a (w.q u)
  have hi : IntervalIntegrable G volume b r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      ((Shield.bounded (a:=a) h.t (w.q_pos u)).mono_set Ioc_subset_Ioi_self)
  have hm : Measurable G := (h.share_cont a w u).measurable.mul p.measurable
  have ht : ContinuousAt G r := (h.share_cont a w u).continuousAt.mul hc
  have hh := intervalIntegral.integral_hasDerivAt_right hi
    hm.stronglyMeasurable.stronglyMeasurableAtFilter ht
  have hd := (hh.const_add (sat (w.q u)*p.mass b)).const_mul (w.lam u)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr] with x hx
  rw [intervalIntegral.integral_of_le hx.le]
  rfl

theorem enclosed_second (a u : ℝ) (hr : b < r)
    (hc : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ p.density x)
    (hs : DifferentiableAt ℝ (share b a w u) r) :
    HasDerivAt (deriv (Readout.enclosed p b a w u))
      (w.lam u * (share b a w u r * deriv p.density r +
        deriv (share b a w u) r*p.density r)) r := by
  have hd := (hs.hasDerivAt.mul hc.self_of_nhds.hasDerivAt).const_mul (w.lam u)
  rw [add_comm (share b a w u r * deriv p.density r)]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr,hc] with x hx hex
  exact (h.enclosed_radial a u hx hex.continuousAt).deriv

include hw
theorem physical_bound (a u : ℝ) (hr : b ≤ r) :
    0 ≤ Readout.enclosed p b a w u r ∧ 2*Readout.enclosed p b a w u r ≤ r := by
  have hp := h.t.pos.trans_le hr
  have hh := h.live_range hw a hp.le u
  rw [h.at_radius hw a u hr] at hh
  have ht := (le_div_iff₀ hp).mp (show 0 ≤ 2*Readout.enclosed p b a w u r/r by
    linarith [hh.2])
  have he := (div_le_iff₀ hp).mp (show 2*Readout.enclosed p b a w u r/r ≤ 1 by
    linarith [hh.1])
  constructor <;> linarith
end Wide

#print axioms Wide.enclosed_radial
#print axioms Wide.enclosed_second
#print axioms Wide.physical_bound
end SixBirdsBH.Singularity.Retirement
