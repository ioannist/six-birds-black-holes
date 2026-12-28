import SixBirdsBH.Singularity.RetirementDerivatives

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

def compact (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) := C p b a w u r
def logC (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) := log (compact p b a w r u)

include h hw
theorem compact_range (a : ℝ) (hr : 0 ≤ r) (u : ℝ) :
    compact p b a w r u ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (h.basic a hw u hr).2.1,sub_le_self _
    (div_nonneg (mul_nonneg (by norm_num) (h.weak_mass a hw u hr).1) hr)⟩

include ha hk hs
theorem compact_rate (hr : 0 ≤ r) (u : ℝ) :
    DifferentiableAt ℝ (compact p b a w r) u ∧
    |deriv (compact p b a w r) u| ≤ 2*mCost p b a K*(-w.dq u) := by
  obtain ⟨hd,hb⟩ := h.mass_rate hw ha hk hs hr u
  have hj : HasDerivAt (compact p b a w r) (-(2*deriv (M p b a w r) u/r)) u :=
    ((hd.hasDerivAt.const_mul 2).div_const r).const_sub 1
  refine ⟨hj.differentiableAt,?_⟩
  have hf := (cost_nn hs p b a).2
  have hq := neg_nonneg.mpr (w.falling u)
  rw [hj.deriv,abs_neg,abs_div,abs_mul,abs_of_nonneg hr,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rcases hr.eq_or_lt with he|he
  · rw [← he,div_zero]; positivity
  apply (div_le_iff₀ he).mpr
  linarith only [hb]

theorem logC_rate (hr : 0 ≤ r) (u : ℝ) :
    DifferentiableAt ℝ (logC p b a w r) u ∧
    |deriv (logC p b a w r) u| ≤ 4*mCost p b a K*(-w.dq u) := by
  obtain ⟨hd,hb⟩ := h.compact_rate hw ha hk hs hr u
  have ht := (h.compact_range hw a hr u).1
  have hj := hd.hasDerivAt.log ht.ne'
  refine ⟨hj.differentiableAt,?_⟩
  unfold logC
  erw [hj.deriv,abs_div,abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  have hm : 1/2 ≤ compact p b a w r u := le_trans (by norm_num) (h.basic a hw u hr).2.1
  have hh := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (cost_nn hs p b a).2 (neg_nonneg.mpr (w.falling u)))
  linarith only [hh,hb]
end Wide

#print axioms Wide.compact_range
#print axioms Wide.compact_rate
#print axioms Wide.logC_rate
end SixBirdsBH.Singularity.Retirement
