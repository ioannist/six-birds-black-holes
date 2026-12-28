import SixBirdsBH.Singularity.RetirementPrice
import SixBirdsBH.Singularity.RetirementCollar

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)

def share (b a : ℝ) (w : Clock) (u r : ℝ) := sat (w.q u*W b a r)
def rate (p : Frozen) (b : ℝ) := weighted (density p b)
def hold (p : Frozen) (b a : ℝ) (w : Clock) (u r : ℝ) :=
  share b a w u r * rate p b r
def enclosed (p : Frozen) (b a : ℝ) (w : Clock) (u r : ℝ) :=
  w.star * ∫ s in (0:ℝ)..r, hold p b a w u s

theorem share_range (b a : ℝ) (w : Clock) (u r : ℝ) :
    share b a w u r ∈ Icc (0:ℝ) 1 :=
  limits (mul_pos (w.q_pos u) (W_pos _ _ _)).le

theorem rate_meas (p : Frozen) (b : ℝ) : Measurable (rate p b) :=
  (measurable_id.pow_const 2).mul (measurable p b)
theorem last_level (hw : w.Fits) : w.star ≤ 1 := by
  obtain ⟨_,ht,hu⟩ := w.ordered hw
  rw [← w.law le_rfl]
  exact w.level hw (ht.trans hu).le

include h
theorem share_cont (a : ℝ) (w : Clock) (u : ℝ) : Continuous (share b a w u) :=
  Readout.sat_cont.comp (continuous_const.mul (W_cont h.t.pos a))
theorem rate_nn (r : ℝ) : 0 ≤ rate p b r :=
  mul_nonneg (sq_nonneg r) (h.density_range _).1

theorem hold_bounds (a : ℝ) (w : Clock) (u r : ℝ) :
    hold p b a w u r ∈ Icc (0:ℝ) (rate p b r) :=
  ⟨mul_nonneg (share_range _ _ _ _ _).1 (h.rate_nn _),
    mul_le_of_le_one_left (h.rate_nn _) (share_range _ _ _ _ _).2⟩

theorem hold_int (a : ℝ) (w : Clock) (u r : ℝ) :
    IntervalIntegrable (hold p b a w u) volume 0 r := by
  have hh := h.finite_density r
  rw [intervalIntegrable_iff] at hh ⊢
  refine hh.mono' (((h.share_cont a w u).measurable.mul
    (rate_meas p b)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (h.hold_bounds a w u x).1]
  exact (h.hold_bounds a w u x).2

theorem weak_mass (a : ℝ) (hw : w.Fits) (u : ℝ) (hr : 0 ≤ r) :
    enclosed p b a w u r ∈ Icc (0:ℝ) (r/8) := by
  have hn := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hr
    (fun x => (h.hold_bounds a w u x).1)
  have he := intervalIntegral.integral_mono_on (μ:=volume) hr
    (h.hold_int a w u r) (h.finite_density r) (fun x _ => (h.hold_bounds a w u x).2)
  exact ⟨mul_nonneg (Readout.final_level hw).le hn,
    (mul_le_of_le_one_left hn (last_level hw)).trans (he.trans (h.stock_bound hr).2)⟩

theorem weak (a : ℝ) (hw : w.Fits) (u : ℝ) (hr : 0 ≤ r) :
    2*enclosed p b a w u r/r ≤ 1/4 := by
  rcases hr.eq_or_lt with he|he
  · rw [← he,div_zero]; norm_num
  exact (div_le_iff₀ he).mpr (by linarith [(h.weak_mass a hw u hr).2])
end Wide

#print axioms Wide.share_range
#print axioms Wide.rate_meas
#print axioms Wide.last_level
#print axioms Wide.share_cont
#print axioms Wide.rate_nn
#print axioms Wide.hold_bounds
#print axioms Wide.hold_int
#print axioms Wide.weak_mass
#print axioms Wide.weak
end SixBirdsBH.Singularity.Retirement
