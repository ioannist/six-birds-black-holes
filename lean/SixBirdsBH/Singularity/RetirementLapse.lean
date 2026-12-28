import SixBirdsBH.Singularity.RetirementInside

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)

def blend (b r : ℝ) := cut (4*r/b)
def cf (p : Frozen) (b : ℝ) := p.a/4*b^(-3-p.k)
def fbar (p : Frozen) (b r : ℝ) :=
  (1-blend b r)*(cf p b*r) + blend b r*p.slope (max (b/2) r)

theorem blend_cont (b : ℝ) : Continuous (blend b) :=
  Readout.cut_cont.comp ((continuous_const.mul continuous_id').div_const _)
theorem blend_range (b r : ℝ) : blend b r ∈ Icc (0:ℝ) 1 := cut_range _

include h
theorem cf_pos : 0 < cf p b := mul_pos (by linarith [p.lapse]) (rpow_pos_of_pos h.t.pos _)

theorem cf_le (hr : b/2 ≤ r) (ht : r ≤ b) : cf p b*r ≤ p.slope r := by
  have hb := h.t.pos
  have hp := p.lapse
  have hs : 0 < r := by linarith
  calc
    _ ≤ cf p b*b := mul_le_mul_of_nonneg_left ht h.cf_pos.le
    _ = p.a/4*b^(-2-p.k) := by
      rw [cf,mul_assoc,← Real.rpow_add_one hb.ne',show -3-p.k+1 = -2-p.k by ring]
    _ ≤ p.a/2*r^(-2-p.k) := mul_le_mul (by linarith)
        (rpow_le_rpow_of_nonpos hs ht (by linarith [p.small.1]))
        (by positivity) (by positivity)
    _ ≤ _ := h.half r (by linarith)

theorem fbar_inner (hr : r ≤ b/2) : fbar p b r = cf p b*r := by
  have hu : blend b r = 0 := low ((div_le_iff₀ h.t.pos).mpr (by linarith))
  simp [fbar,hu]
theorem fbar_outer (hr : 3*b/4 ≤ r) : fbar p b r = p.slope r := by
  have hb := h.t.pos
  have hu : blend b r = 1 := high ((le_div_iff₀ hb).mpr (by linarith))
  simp [fbar,hu,max_eq_right (by linarith : b/2 ≤ r)]

theorem fbar_cont : Continuous (fbar p b) := by
  have hb := h.t.pos
  have hp : Continuous (fun r : ℝ => p.slope (max (b/2) r)) :=
    h.continuous.comp_continuous (continuous_const.max continuous_id')
      (fun r => lt_of_lt_of_le (by linarith : b/4 < b/2) (le_max_left _ _))
  exact ((continuous_const.sub (blend_cont b)).mul (continuous_const.mul continuous_id')).add
    ((blend_cont b).mul hp)

theorem fbar_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ fbar p b r := by
  have hb := h.t.pos
  have hp := h.pos _ ((show b/4 ≤ b/2 by linarith).trans (le_max_left _ r))
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (blend_range b r).2) (mul_nonneg h.cf_pos.le hr))
    (mul_nonneg (blend_range b r).1 hp.le)
end Wide

#print axioms Wide.blend_cont
#print axioms Wide.blend_range
#print axioms Wide.cf_pos
#print axioms Wide.cf_le
#print axioms Wide.fbar_inner
#print axioms Wide.fbar_outer
#print axioms Wide.fbar_cont
#print axioms Wide.fbar_nonneg
end SixBirdsBH.Singularity.Retirement
