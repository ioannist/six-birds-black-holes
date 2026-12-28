import SixBirdsBH.Singularity.MatchedSourcePulse
import SixBirdsBH.Singularity.MatchedSourceWeights

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Pulse
open Sphere
variable {c C m z h k n f r R s t : ℝ} {S A H E : Form}

def least (m z h : ℝ) := min (m/width m z h) (min (z*m) m)

theorem reserve (hm : 0 < m) (hz : 0 < z) (hh : 0 < h) (hc : 0 < c)
    (hu : 6*C^2*(z*m) ≤ c) (hv : 6*C^2*z ≤ c*h)
    (hk : |k| ≤ C/h) (hn : |n| ≤ C*(z*m))
    (hr : c*m/width m z h ≤ r) (hs : c*(z*m) ≤ s) (ht : c*m ≤ t+R) :
    let w := least m z h
    0 < w ∧ c/2*w ≤ r-3/2*k^2 ∧ c/2*w ≤ s-3/2*n^2 ∧ c/2*w ≤ t+(R-3/2*k*n) := by
  obtain ⟨sk,sn,sm⟩ := mean hm hz hh hu hv hk hn
  have hw : 0 < width m z h := by unfold width; positivity
  have hx : 0 < least m z h := by unfold least; positivity
  have ha : least m z h ≤ m/width m z h := min_le_left _ _
  have hb : least m z h ≤ z*m := (min_le_right _ _).trans (min_le_left _ _)
  have he : least m z h ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  rw [mul_div_assoc] at hr sk
  refine ⟨hx,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ha hc.le,hr,sk,mul_pos hc hx]
  · linarith only [mul_le_mul_of_nonneg_left hb hc.le,hs,sn,mul_pos hc hx]
  · linarith only [mul_le_mul_of_nonneg_left he hc.le,ht,(abs_le.mp sm).2,mul_pos hc hx]

theorem drive (hm : 0 < m) (hz : 0 < z) (hh : 0 < h) (hc : 0 < c)
    (hu : 6*C^2*(z*m) ≤ c) (hv : 6*C^2*z ≤ c*h)
    (hk : |k| ≤ C/h) (hn : |n| ≤ C*(z*m))
    (hr : c*m/width m z h ≤ r) (hs : c*(z*m) ≤ s) (ht : c*m ≤ t+R)
    (he : Bounds (least m z h) (least m z h) (least m z h) (c/128) E) :
    let A := block r R s t - dust k n - E
    Positive (kinetic nullMetric4D A (A 0 1)) := by
  obtain ⟨hw,h₁,h₂,h₃⟩ := reserve hm hz hh hc hu hv hk hn hr hs ht
  have hB : block r R s t - dust k n =
      block (r-3/2*k^2) (R-3/2*k*n) (s-3/2*n^2) t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block,dust,spherical]
  dsimp only
  rw [hB]
  have h0 := full (γ:=0) (D:=0) (by positivity : 0 < c/2) hw le_rfl le_rfl zero_le_one
    h₁ (by simpa using h₂) h₃ (a:=c/128) (E:=E) (by simpa [angles] using he) (by linarith)
  simpa only [step,zero_mul,zero_div,add_zero] using h0

end Pulse

#print axioms Pulse.reserve
#print axioms Pulse.drive
end SixBirdsBH.Singularity.MatchedSource
