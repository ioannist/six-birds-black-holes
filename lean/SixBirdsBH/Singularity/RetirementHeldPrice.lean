import SixBirdsBH.Singularity.RetirementHeldRates

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Held
open Real Wide
variable {p : Frozen} {b r a u K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)
variable {j : Core} {P : ℝ} (hj : j.Regular b) (hb : j.Bound b P)

include h hb ha hk hs
include hp in
theorem lb_price (w : Clock) (u : ℝ) (hr : 0 ≤ r) :
    DifferentiableAt ℝ (lb j p b a w r) u ∧
    |deriv (lb j p b a w r) u| ≤ (lCost p b a K+P)*(-w.dq u) := by
  have hn := neg_nonneg.mpr (w.falling u)
  have he := zero_le_one.trans hb.1
  rcases lt_or_ge r b with ht|ht
  · have hh : lb j p b a w r = fun v => logB p b a w b v + w.q v*j.change b r := by
      funext v
      rw [lb,light,if_pos ht,log_mul (show 0 < B p b a w v b from exp_pos _).ne' (exp_pos _).ne',log_exp]
      rfl
    obtain ⟨hl,hu⟩ := h.lapse_rate hp ha hk hs w h.t.pos.le u
    have hd := hl.hasDerivAt.add ((w.q_rate u).mul_const (j.change b r))
    rw [hh]
    refine ⟨hd.differentiableAt,?_⟩
    erw [hd.deriv,add_mul]
    refine (abs_add_le ..).trans (add_le_add hu ?_)
    rw [abs_mul,abs_of_nonpos (w.falling u),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb.2 r ⟨hr,ht.le⟩).2 hn
  have hh : lb j p b a w r = logB p b a w r := by
    funext v; rw [lb,light,if_neg (not_lt.mpr ht)]; rfl
  rw [hh]
  obtain ⟨hl,hu⟩ := h.lapse_rate hp ha hk hs w hr u
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) hn)⟩

include hw in
theorem lc_price (hu : Ready w P u) (hr : 0 ≤ r) :
    DifferentiableAt ℝ (lc j p b a w r) u ∧
    |deriv (lc j p b a w r) u| ≤ (4*mCost p b a K+2*P)*(-w.dq u) := by
  have hn := neg_nonneg.mpr (w.falling u)
  have he := zero_le_one.trans hb.1
  have hm := (cost_nn hs p b a).2
  rcases lt_or_ge r b with ht|ht
  · have hc : 1/2 ≤ rad j p b a w u r := (uniform h hw hb a hu hr).2.1
    have hv : 0 < rad j p b a w u r := lt_of_lt_of_le (by norm_num) hc
    have hh : HasDerivAt (fun v => rad j p b a w v r)
        (-(w.star*w.dq u*(1-j.c r))) u := by
      simp only [rad,if_pos ht]
      exact (((w.q_rate u).const_mul w.star).mul_const (1-j.c r)).const_sub 1
    have hd := hh.log hv.ne'
    refine ⟨hd.differentiableAt,?_⟩
    unfold lc
    erw [hd.deriv,abs_div,abs_of_pos hv,abs_neg,abs_mul,abs_mul,
      abs_of_pos (Readout.final_level hw),abs_of_nonpos (w.falling u)]
    have hi := mul_le_mul (mul_le_of_le_one_left hn (last_level hw))
      (hb.2 r ⟨hr,ht.le⟩).1 (abs_nonneg _) hn
    apply (div_le_iff₀ hv).mpr
    exact hi.trans ((by linarith only [mul_nonneg hm hn] :
      -w.dq u*P ≤ (4*mCost p b a K + 2*P)*(-w.dq u)*(1/2)).trans
      (mul_le_mul_of_nonneg_left hc (by positivity)))
  have hh : lc j p b a w r = logC p b a w r := by
    funext v; rw [lc,rad,if_neg (not_lt.mpr ht)]; rfl
  rw [hh]
  obtain ⟨hl,hh'⟩ := h.logC_rate hw ha hk hs hr u
  exact ⟨hl,hh'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn)⟩
end Held

#print axioms Held.lb_price
#print axioms Held.lc_price
end SixBirdsBH.Singularity.Retirement
