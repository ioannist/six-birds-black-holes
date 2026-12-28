import SixBirdsBH.Closure.Smoothness.RetimedCommonRate
import SixBirdsBH.Singularity.RetirementPhysical

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

open SixBirdsBH.Singularity MeasureTheory
open Wide
variable {p : Frozen} {b a r : ℝ} (tube : Tube p b)

theorem monotone_sat {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : sat x ≤ sat y := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
    Readout.sat_cont.continuousOn (fun a _ => (sat_deriv a).differentiableAt.differentiableWithinAt)
    (fun a ha => slope (show 0 < a from interior_subset ha))
  exact hm hx (hx.trans_le h) h

include tube

def edited (p : Frozen) (b a q x : ℝ) :=
  sat (q*W b a x)*p.density x

theorem bounded {q : ℝ} (hq : 0 < q) :
    IntegrableOn (edited p b a q) (Ioi b) := by
  have hm : Measurable (edited p b a q) :=
    (Readout.sat_cont.measurable.comp
      ((W_cont tube.pos a).measurable.const_mul q)).mul p.measurable
  refine tube.integrable.norm.mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  have hh := limits (mul_pos hq (W_pos b a x)).le
  rw [edited,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh.1,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) hh.2

/-- Apply the exact far-integral law to the density. A lower
retirement parameter suffices throughout an arbitrary compact band. -/
theorem saturated (ha : 0 < a) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in atTop, ∀ q ≥ d,
      (∫ x in Ioi r, edited p b a q x) = ∫ x in Ioi r, p.density x := by
  have hh := fractional_far_lapse_eq_stock (stockSlope:=p.density)
    (sat:=sat) tube.pos ha hd Readout.cut_cont (fun _ hx => high hx) (fun _ hx => right hx)
  filter_upwards [hh,eventually_ge_atTop b] with r hr hbr
  intro q hq
  have he : (∫ x in Ioi r, edited p b a d x) = ∫ x in Ioi r, p.density x :=
    neg_injective (Real.exp_injective hr)
  have hc := (bounded (a:=a) tube (hd.trans_le hq)).mono_set (Ioi_subset_Ioi hbr)
  apply le_antisymm
  · apply setIntegral_mono_on hc (tube.integrable.mono_set (Ioi_subset_Ioi hbr)) measurableSet_Ioi
    intro x hx
    exact mul_le_of_le_one_left (tube.tail x (hbr.trans_lt hx)).1
      (limits (mul_pos (hd.trans_le hq) (W_pos b a x)).le).2
  rw [← he]
  apply setIntegral_mono_on ((bounded tube hd).mono_set (Ioi_subset_Ioi hbr)) hc measurableSet_Ioi
  intro x hx
  exact mul_le_mul_of_nonneg_right (monotone_sat (mul_pos hd (W_pos b a x))
    (mul_le_mul_of_nonneg_right hq (W_pos b a x).le)) (tube.tail x (hbr.trans_lt hx)).1

end Shield

#print axioms Shield.monotone_sat
#print axioms Shield.bounded
#print axioms Shield.saturated
end SixBirdsBH.Closure.Smoothness.NarrowStation
