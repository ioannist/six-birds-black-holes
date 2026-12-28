import SixBirdsBH.Singularity.FormationFront
import SixBirdsBH.Singularity.FormationBlend

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
open MeasureTheory Ball

theorem lower {r x D w m : ℝ} (hr : r ∈ window) (hx : 0 ≤ x)
    (hd : D ≤ 1/1000) (hw : 1 ≤ w) (hm : m ≤ 1/((17/5)*(1-1/1000))^3) :
    1/16 < 4*x/r^3-2*D/r^2+w*(4*(7/10)/r^3-1/r^2-2*(3/10)*m+1/r^2)-1/r^2 := by
  have hp : 1 < r := by linarith [hr.1]
  have h₀ : 0 < r := by linarith
  have ha := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4*(7/10))
    (pow_pos h₀ 3) (pow_le_pow_left₀ h₀.le hr.2 3)
  have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ)<(99/50)^2) (pow_le_pow_left₀ (by norm_num) hr.1 2)
  have hc : 2*D/r^2 ≤ 2*(1/1000) := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans
      (div_le_self (by norm_num) (one_le_pow₀ hp.le))
  have hz : 0 ≤ 4*x/r^3 := by positivity
  ring_nf at ha hb hm
  have hq : 0 < 4*(7/10)/r^3-1/r^2-2*(3/10)*m+1/r^2 := by
    ring_nf
    linarith only [ha,hm]
  have hf := le_mul_of_one_le_left hq.le hw
  ring_nf at hc hz hf ⊢
  linarith only [ha,hb,hc,hm,hz,hf]

/-- On the full smoothed window the inverse cubic moment enters
the actual derivative without a radial factor. -/
theorem cap_at {p : Plant} {r b D w : ℝ} {a : ℝ → ℝ} (f : Blend p)
    (hr : r ∈ window) (h : HasDerivAt a D r) (hx : 0 ≤ b+a r)
    (hd : D ≤ 1/1000) (hw : 1 ≤ w) :
    ∃ z, 1/16 < z ∧ HasDerivAt
      (fun s => (1-2*(b+a s+w*p.Q s)/s)/s) z r := by
  letI := f.second
  have hp : 0 < r := by linarith [hr.1]
  have he := (forming_trapped_band_collar_margins_and_cap_deriv
    (heldCore:=b) (qWeight:=w) (μ3:=moment f.B) hp h).2.2.2.2
  refine ⟨_,lower hr hx hd hw f.outer.inverse,he.congr_of_eventuallyEq ?_⟩
  filter_upwards [f.collar hr] with s hs
  rw [hs]

end Plant

#print axioms Plant.lower
#print axioms Plant.cap_at
end SixBirdsBH.Singularity.Formation
