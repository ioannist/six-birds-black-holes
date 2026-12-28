import Mathlib.Analysis.Real.Pi.Bounds
import SixBirdsBH.Singularity.MatchedSourceTrain

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {b c d h k : ℝ}
def coupling : ℝ := 4/(360*Real.pi)
def pressure (k b d h : ℝ) :=
  b+h-k*(b^2/3+2*b*h/3-d^2/12+d*h/3)
def radial (k b d h : ℝ) := 2*h*(1-2*k/3*(b-d))
def temporal (k b d h : ℝ) := d*(1-k*(2*b/3+2*h+d/3))
def shifted (k b d h : ℝ) := -pressure k b d h + d/2

theorem four_fields : 0 < coupling ∧ coupling < 1/200 := by
  unfold coupling
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith [Real.pi_gt_three]

theorem shell_rows (hk : 0 ≤ k) (hk' : k ≤ 1/200) (hb : b ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (ht : c^2*d ≤ 1) :
    h ≤ radial k b d h ∧ 9*d/10 ≤ temporal k b d h - 8*k^2*c^2*h*d^2 := by
  have hc : k*(b-d) ≤ k := mul_le_of_le_one_right hk (by linarith)
  have he : k*(2*b/3+2*h+d/3) ≤ k*(3/2) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  have hf : k^2*(c^2*d)*h ≤ (1/200:ℝ)^2*1*(1/4) := by gcongr
  constructor
  · unfold radial
    nlinarith only [mul_nonneg hh (show 0 ≤ 1/2-2/3*(k*(b-d)) by linarith)]
  · unfold temporal
    have hu : 9/10 ≤ 1-k*(2*b/3+2*h+d/3) - 8*k^2*(c^2*d)*h := by linarith
    linarith only [mul_le_mul_of_nonneg_right hu hd.le]

def core (b c d h x y S : ℝ) :=
  radial coupling b d h*x^2 + temporal coupling b d h*y^2 -
  2*(2*coupling*h*d)*c*x*y + pressure coupling b d h*(S-y^2)

/-- The shifted leading form, with y the time coordinate, x the
tilted normal and S the sum of the three spatial squares. This
identity works also when h=0, without dividing by the curvature. -/
theorem square_completion (b c d h x y S : ℝ) :
    core b c d h x y S + shifted coupling b d h*(S-y^2) =
    (radial coupling b d h-h/2)*x^2 +
    (temporal coupling b d h-8*coupling^2*c^2*h*d^2)*y^2 +
    h/2*(x-4*coupling*c*d*y)^2 + d/2*(S-y^2) := by
  unfold core shifted
  ring

theorem shell_floor (hb : b ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1/4) (ht : c^2*d ≤ 1)
    (x y S : ℝ) (hs : 0 ≤ S) :
    2*d/5*(S+y^2) ≤ core b c d h x y S + shifted coupling b d h*(S-y^2) := by
  obtain ⟨hr,hu⟩ := shell_rows four_fields.1.le four_fields.2.le hb hd hd' hh hh' ht
  rw [square_completion]
  linarith only [mul_nonneg (by linarith : 0 ≤ radial coupling b d h-h/2) (sq_nonneg x),
    mul_le_mul_of_nonneg_right hu (sq_nonneg y),
    mul_nonneg (show 0 ≤ h/2 by positivity) (sq_nonneg (x-4*coupling*c*d*y)),
    mul_nonneg hd.le hs]

#print axioms four_fields
#print axioms shell_rows
#print axioms square_completion
#print axioms shell_floor
end SixBirdsBH.Singularity.MatchedSource
