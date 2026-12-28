import SixBirdsBH.Singularity.RetirementWhole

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

def lCost (p : Frozen) (b a K : ℝ) := K*bill (fbar p b) b a
def mCost (p : Frozen) (b a K : ℝ) := K*(1+bill (rate p b) b a)
def logB (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) := log (B p b a w u r)
def M (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) := enclosed p b a w u r

include hs in
theorem cost_nn (p : Frozen) (b a : ℝ) :
    0 ≤ lCost p b a K ∧ 0 ≤ mCost p b a K :=
  ⟨mul_nonneg (zero_le_one.trans hs.1) (bill_nn _ _ _),
    mul_nonneg (zero_le_one.trans hs.1) (add_nonneg zero_le_one (bill_nn _ _ _))⟩

include h ha hk hs
include hp in
theorem lapse_rate (w : Clock) (hr : 0 ≤ r) (u : ℝ) :
    DifferentiableAt ℝ (logB p b a w r) u ∧
    |deriv (logB p b a w r) u| ≤ lCost p b a K*(-w.dq u) := by
  have hc := (W_cont h.t.pos a).measurable
  have hi := h.paid hp ha hk
  have hm := Ioi_subset_Ioi hr
  have he := differentiate hs (W_pos b a) hc h.fbar_cont.measurable
    (h.fbar_integrable.mono_set hm) (hi.mono_set hm) (w.q_pos u)
  have heq : logB p b a w r =
      fun v => -run (W b a) (fbar p b) (volume.restrict (Ioi r)) (w.q v) := by
    funext v
    rw [logB,B,fractionalEscapeLapse,Real.log_exp]
    rfl
  rw [heq]
  have hd := (he.1.comp u (w.q_rate u)).neg
  refine ⟨hd.differentiableAt,?_⟩
  erw [hd.deriv,abs_neg,abs_mul,abs_of_nonpos (w.falling u)]
  exact mul_le_mul_of_nonneg_right
    (he.2.trans (mul_le_mul_of_nonneg_left (charges hi hm) (zero_le_one.trans hs.1)))
    (neg_nonneg.mpr (w.falling _))

include hw in
theorem mass_rate (hr : 0 ≤ r) (u : ℝ) :
    DifferentiableAt ℝ (M p b a w r) u ∧
    |deriv (M p b a w r) u| ≤ mCost p b a K*r*(-w.dq u) := by
  have hh := h.rate_paid ha hk
  have he := differentiate hs (W_pos b a) (W_cont h.t.pos a).measurable (rate_meas p b)
    (h.rate_int hr) (hh.mono_set Ioc_subset_Ioi_self) (w.q_pos u)
  have heq : M p b a w r =
      fun v => w.star*run (W b a) (rate p b) (volume.restrict (Ioc 0 r)) (w.q v) := by
    funext v
    rw [M,enclosed,intervalIntegral.integral_of_le hr]
    rfl
  rw [heq]
  have hd := (he.1.comp u (w.q_rate u)).const_mul w.star
  refine ⟨hd.differentiableAt,?_⟩
  erw [hd.deriv,abs_mul,abs_of_pos (Readout.final_level hw)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (last_level hw)).trans ?_
  rw [abs_mul,abs_of_nonpos (w.falling u),mCost,mul_assoc K]
  exact mul_le_mul_of_nonneg_right
    (he.2.trans (mul_le_mul_of_nonneg_left (h.rate_cost ha hk hr) (zero_le_one.trans hs.1)))
    (neg_nonneg.mpr (w.falling _))
end Wide

#print axioms Wide.cost_nn
#print axioms Wide.lapse_rate
#print axioms Wide.mass_rate
end SixBirdsBH.Singularity.Retirement
