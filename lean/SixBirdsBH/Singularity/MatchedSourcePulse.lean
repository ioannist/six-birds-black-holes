import SixBirdsBH.Singularity.MatchedSourceCollar

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Pulse
variable {c C m z h k n : ℝ}
def width (m z h : ℝ) := h * (z*m)
def dust (k n : ℝ) := spherical (3/2*k^2) (3/2*k*n) (3/2*n^2) 0

/-- Choose the lapse factor after fixing the taper, constants and
stock, retaining both radial costs. -/
theorem choice (hm : 0 < m) (hc : 0 < c) (hC : 0 < C) (hh : 0 < h) :
    ∃ z : ℝ, 0 < z ∧ ∀ u ∈ Ioc 0 z, 6*C^2*(u*m) ≤ c ∧ 6*C^2*u ≤ c*h := by
  refine ⟨min (c/(6*C^2*m)) (c*h/(6*C^2)),by positivity,?_⟩
  rintro u ⟨_,hu⟩
  obtain ⟨hl,hr⟩ := le_min_iff.mp hu
  constructor
  · linarith only [(le_div_iff₀ (by positivity)).mp hl]
  · linarith only [(le_div_iff₀ (by positivity)).mp hr]

/-- k,n are the true K and N derivatives of log F including both
cutoffs. The 1/h factor already includes the radial part of k. -/
theorem mean (hm : 0 < m) (hz : 0 < z) (hh : 0 < h)
    (hu : 6*C^2*(z*m) ≤ c) (hv : 6*C^2*z ≤ c*h)
    (hk : |k| ≤ C/h) (hn : |n| ≤ C*(z*m)) :
    3/2*k^2 ≤ c*m/width m z h/4 ∧
    3/2*n^2 ≤ c*(z*m)/4 ∧ |3/2*k*n| ≤ c*m/4 := by
  have hw : 0 < width m z h := by unfold width; positivity
  have sk := pow_le_pow_left₀ (abs_nonneg _) hk 2
  have sn := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs,div_pow] at sk
  rw [sq_abs] at sn
  have sk' := (le_div_iff₀ (by positivity)).mp sk
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < 4*width m z h by positivity)
    rw [show c*m/width m z h/4 * (4*width m z h) = c*m by field_simp]
    apply le_of_mul_le_mul_right _ hh
    unfold width
    linarith only [mul_le_mul_of_nonneg_right sk' (show 0 ≤ z*m by positivity),
      mul_le_mul_of_nonneg_right hv hm.le]
  · linarith only [sn,mul_le_mul_of_nonneg_right hu (show 0 ≤ z*m by positivity)]
  · have hh' := mul_le_mul hk hn (abs_nonneg _) ((abs_nonneg _).trans hk)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    have hh'' := (mul_le_mul_of_nonneg_right hh' hh.le)
    rw [show C/h*(C*(z*m))*h = C^2*z*m by field_simp] at hh''
    apply le_of_mul_le_mul_right _ hh
    linarith only [hh'',mul_le_mul_of_nonneg_right hv hm.le]

end Pulse

#print axioms Pulse.choice
#print axioms Pulse.mean
end SixBirdsBH.Singularity.MatchedSource
