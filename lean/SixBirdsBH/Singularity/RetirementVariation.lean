import SixBirdsBH.Singularity.RetirementChanging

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

def pay (p : Frozen) (b a K : ℝ) := lCost p b a K + 4 + 8*mCost p b a K

include h hw ha hk hs
theorem live_rate (hr : 0 ≤ r) (u : ℝ) :
    DifferentiableAt ℝ (live p b a w r) u ∧
    |deriv (live p b a w r) u| ≤ 2*w.price u + 4*mCost p b a K*(-w.dq u) := by
  obtain ⟨hd,hb⟩ := h.compact_rate hw ha hk hs hr u
  have hn := (w.price_range u).1
  have hv := Readout.final_level hw
  have he : HasDerivAt (bump w) (-w.price u/w.star) u := (w.lam_rate u).div_const _
  have hx := (he.mul (hd.hasDerivAt.const_sub 1)).const_sub 1
  obtain ⟨hm,hu⟩ := h.compact_range hw a hr u
  obtain ⟨hl,ht⟩ := bump_bound hw u
  have hj : |-w.price u/w.star| ≤ 2*w.price u := by
    rw [abs_div,abs_of_pos hv,abs_neg,abs_of_nonneg hn]
    exact (div_le_iff₀ hv).mpr (by linarith only [hn,mul_le_mul_of_nonneg_left (w.reserve hw).le hn])
  refine ⟨hx.differentiableAt,?_⟩
  unfold live
  erw [hx.deriv,abs_neg]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hm.le)).trans hj
  rw [abs_mul,abs_of_nonneg hl,abs_neg]
  exact (mul_le_mul ht hb (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem live_log_rate (hr : 0 ≤ r) (u : ℝ) :
    |deriv (logLive p b a w r) u| ≤ 4*w.price u + 8*mCost p b a K*(-w.dq u) := by
  obtain ⟨hd,hh⟩ := h.live_rate hw ha hk hs hr u
  have he := (h.live_range hw a hr u).1
  have hu : 0 < live p b a w r u := lt_of_lt_of_le (by norm_num) he
  unfold logLive
  erw [(hd.hasDerivAt.log hu.ne').deriv,abs_div,abs_of_pos hu]
  apply (div_le_iff₀ hu).mpr
  have hn := (cost_nn hs p b a).2
  have hv := neg_nonneg.mpr (w.falling u)
  have hp := (w.price_range u).1
  exact le_trans (by linarith only [hh]) (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 4*w.price u + 8*mCost p b a K*(-w.dq u)))

include hp in
theorem exterior_cost (hr : 0 ≤ r) (u : ℝ) :
    |deriv (logB p b a w r) u| + |deriv (logLive p b a w r) u| ≤
      pay p b a K*(-(w.dq u + -w.price u)) := by
  have hh := h.live_log_rate hw ha hk hs hr u
  have ht := (h.lapse_rate hp ha hk hs w hr u).2
  have hn := (w.price_range u).1
  obtain ⟨hl,hm⟩ := cost_nn hs p b a
  unfold pay
  linarith only [hh,ht,w.falling u,mul_nonneg hl hn,mul_nonneg hm hn]
end Wide

#print axioms Wide.live_rate
#print axioms Wide.live_log_rate
#print axioms Wide.exterior_cost
end SixBirdsBH.Singularity.Retirement
