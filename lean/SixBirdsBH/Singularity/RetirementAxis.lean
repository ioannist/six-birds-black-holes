import SixBirdsBH.Singularity.RetirementSky

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
variable {K : ℝ}
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

include h
theorem axis_stock (hr : 0 ≤ r) (ht : r ≤ b/4) :
    mbar p b r = r^3/3*density p b 0 := by
  have hb := h.t.pos
  have hz : (0:ℝ) ≤ b/4 := by linarith
  have he : EqOn (weighted (density p b)) (fun x => x^2*density p b 0) (uIcc 0 r) := by
    rw [uIcc_of_le hr]
    intro x hx
    dsimp only [weighted,density,base]
    rw [(inside hb (hx.2.trans ht)).2.1,(inside hb (hx.2.trans ht)).2.2,
      (inside hb hz).2.1,(inside hb hz).2.2]
  rw [mbar,ball,intervalIntegral.integral_congr he,intervalIntegral.integral_mul_const,integral_pow]
  norm_num

theorem axis_metric (a : ℝ) (hq : w.q u ≤ 1/2) (hr : 0 ≤ r) (ht : r ≤ b/4) :
    D p b a w r u = 0 ∧
    C p b a w u r = 1-(2*w.star*w.q u*density p b 0/3)*r^2 ∧
    share b a w u r * fbar p b r = w.q u * cf p b * r := by
  have hb := h.t.pos
  rw [D,(inside hb ht).1,zero_mul,C,h.late_core a hq hr (by linarith),h.axis_stock hr ht,
    h.fbar_inner (by linarith),share,W,Readout.flat hb a (by linarith : r ≤ 2*b),
    mul_one,left hq]
  refine ⟨rfl,?_,by ring⟩
  rcases hr.eq_or_lt with he|he
  · simp [← he]
  field_simp
  <;> ring

theorem axis_rate (a : ℝ) (hq : w.q u < 1/2) (hr : 0 ≤ r) (ht : r ≤ b/4) :
    HasDerivAt (compact p b a w r) (-(2*w.star*w.dq u*density p b 0/3)*r^2) u := by
  have hd := (((((w.q_rate u).const_mul (2*w.star)).mul_const
    (density p b 0)).div_const 3).mul_const (r^2)).const_sub 1
  refine (hd.congr_deriv (by rw [neg_mul])).congr_of_eventuallyEq ?_
  filter_upwards [(w.q_rate u).continuousAt.eventually (gt_mem_nhds hq)] with v hv
  exact (h.axis_metric a (le_of_lt hv) hr ht).2.1
end Wide

#print axioms Wide.axis_stock
#print axioms Wide.axis_metric
#print axioms Wide.axis_rate
end SixBirdsBH.Singularity.Retirement
