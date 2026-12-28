import SixBirdsBH.Singularity.MatchedSourcePerturbation

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Shoulder
variable {R S : Form} {b c l d h C : ℝ}
def gain (C : ℝ) : ℝ := (finite_gain C).choose
theorem pos_gain (C : ℝ) : 0 < gain C := (finite_gain C).choose_spec.1

def seed (b c l d h : ℝ) :=
  spherical (-(b+h)+2*h*c^2+d) (2*h*c*l) (b+h+2*h*l^2) (b+h)

/-- The equality 'identity' is the complete matrix identity in the
quotient by l²-c²-1 checked in check_matched_source_rows.shell. -/
def Contract : Prop := ∀ b c l d h : ℝ, l^2-c^2=1 →
  localRic (seed b c l d h) = leading b c d h l

/-- U is the exact field carrying the center anisotropy before
the taper and trajectory terms. R is the true shell Ricci.
W, f, i, q are in the common orthonormal units *after* reversal. -/
structure Optical (R S : Form) (b c l d h C : ℝ) where
  U : Form
  W : Form
  free : Form
  incident : Form
  quiet : Form
  bsmall : b ≤ 1
  dpos : 0 < d
  dsmall : d ≤ 1
  rise : 0 ≤ h
  peak : h ≤ 1/4
  tilt : c^2*d ≤ 1
  unit : l^2-c^2=1
  D : ‖entries (seed b c l d h)‖ ≤ C
  center : ‖entries U‖ ≤ C
  actual : ‖entries R‖ ≤ C
  anisotropy : ‖entries (seed b c l d h) - entries U‖ ≤ (d/20)/gain C
  taper : ‖entries U - entries R‖ ≤ (d/25)/gain C
  weyl : ∀ i j, |W i j| ≤ d/80
  rel : ∀ i j, |free i j| ≤ d/1200
  train : ∀ i j, |incident i j| ≤ d/1200
  off : ∀ i j, |quiet i j| ≤ d/1200
  fields : S = coupling • rev eta eta (anomaly R) + W + (free + incident + quiet)

theorem Optical.floor (o : Optical R S b c l d h C) (identity : Contract) :
    (∀ v, d/4 * dotProduct v v ≤ test (kinetic eta (R-S) (shifted coupling b d h)) v) ∧
    Positive (kinetic eta (R-S) (shifted coupling b d h)) := by
  have hd := o.dpos
  have hL := (finite_gain C).choose_spec.2
  have hA := hL _ _ o.D o.center (d/20) (by positivity) o.anisotropy
  have hT := hL _ _ o.center o.actual (d/25) (by positivity) o.taper
  have hW : Cost o.W (d/20) := Cost.small (by positivity) fun i j => by linarith [o.weyl i j]
  have small (F : Form) (hf : ∀ i j, |F i j| ≤ d/1200) : Price F (d/300) :=
    (Cost.small (by positivity) (fun i j => by linarith [hf i j])).bill
  have hs := (((small _ o.rel).add (small _ o.train)).add (small _ o.off)).weaken
    (by linarith : d/300+d/300+d/300 ≤ d/100)
  have he : R-S = leading b c d h l -
      (localRic (seed b c l d h) - localRic o.U + o.W +
      (localRic o.U - localRic R) + (o.free + o.incident + o.quiet)) := by
    rw [← identity _ _ _ _ _ o.unit]
    conv_lhs => rw [o.fields]
    unfold localRic
    abel
  rw [he]
  exact charged_shell o.bsmall hd o.dsmall o.rise o.peak o.tilt l _ _ _ _ hA.bill hW.bill hT.bill hs
end Shoulder

#print axioms Shoulder.pos_gain
#print axioms Shoulder.Optical.floor
end SixBirdsBH.Singularity.MatchedSource
