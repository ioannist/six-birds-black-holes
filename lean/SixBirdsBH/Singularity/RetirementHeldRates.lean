import SixBirdsBH.Singularity.RetirementPassage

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

def lb (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) :=
  log (light j p b a w u r)
def lc (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) :=
  log (rad j p b a w u r)
def lapse (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) :=
  light j p b a w u r * √(rad j p b a w u r)
def shift (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (d r u : ℝ) :=
  switch d r*((light j p b a w u r*rad j p b a w u r)⁻¹-1)
def ln (j : Core) (p : Frozen) (b a : ℝ) (w : Clock) (r u : ℝ) :=
  log (lapse j p b a w r u)

include h hb hw
theorem metric (a d : ℝ) (hu : Ready w P u) (hr : 0 ≤ r) :
    lowN p b P ≤ lapse j p b a w r u ∧ |shift j p b a w d r u| ≤ highD p b P := by
  obtain ⟨hl,hc⟩ := uniform h hw hb a hu hr
  have he := speed h hw hb a hu hr
  obtain ⟨hn,hf⟩ := positive p b P
  have h₀ : 0 ≤ rad j p b a w u r := (by norm_num : (0:ℝ) ≤ 1/2).trans hc.1
  have h₁ : 1/2 ≤ √(rad j p b a w u r) :=
    (le_sqrt (by norm_num) h₀).mpr (by linarith [hc.1])
  constructor
  · rw [lowN,div_eq_mul_one_div]
    exact mul_le_mul hl h₁ (by norm_num) (hn.le.trans hl)
  rw [shift,abs_mul,abs_of_nonneg (range d r).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (range d r).2).trans ((abs_sub _ _).trans ?_)
  rw [abs_of_pos (inv_pos.mpr (hf.trans_le he)),abs_one]
  exact add_le_add_left (inv_anti₀ hf he) _

theorem split (a : ℝ) (hu : Ready w P u) (hr : 0 ≤ r) :
    ln j p b a w r =ᶠ[𝓝 u] fun v => lb j p b a w r v + lc j p b a w r v/2 := by
  have hh := (w.q_rate u).continuousAt
  filter_upwards [lt_mem_nhds hu.1,hh.eventually (gt_mem_nhds hu.2.1),
    (hh.mul_const P).eventually (gt_mem_nhds hu.2.2)] with v hv hq ht
  obtain ⟨hl,hc⟩ := uniform h hw hb a (show Ready w P v from ⟨hv,hq,ht⟩) hr
  have hf := (positive p b P).1.trans_le hl
  have hx : 0 < rad j p b a w v r := lt_of_lt_of_le (by norm_num) hc.1
  rw [ln,lapse,log_mul hf.ne' (sqrt_pos_of_pos hx).ne',Real.log_sqrt hx.le]
  rfl
end Held

#print axioms Held.metric
#print axioms Held.split
end SixBirdsBH.Singularity.Retirement
