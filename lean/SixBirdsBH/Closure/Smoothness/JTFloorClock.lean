import SixBirdsBH.Closure.Smoothness.JTFloorReturn

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open PhysicalRealizationGeometry
open Real
namespace Floor

namespace Reference
/-- The selected common stiffness L, w=T_s, v=T_x, r=R_s, b=R_x.
These are the two velocity and two spatial coordinates of CURRENT. -/
def action (L w v r b : ℝ) :=
  L^2*(1-v^2)/(2*w) + L^2*((1-v^2)*r^2/w+2*v*r*b-w*b^2)/2

def form (r x y : ℝ) := x^2+(y-r*x)^2

/-- Exact Taylor identities. These exhibit both Hessians and their
signs without a numerical approximation to the second derivative. -/
theorem velocity {L w v r b t x y : ℝ} (hw : 0 < w) (h : 0 < w+t*x) :
    action L (w+t*x) v (r+t*y) b = action L w v r b +
      t*L^2*((1-v^2)/2*(2*r*y/w-(1+r^2)*x/w^2)+v*y*b-x*b^2/2) +
      t^2/2*(L^2*(1-v^2)/(w+t*x))*form r (x/w) y := by
  unfold action form
  field_simp
  <;> ring

theorem spatial {L w v r b t x y : ℝ} (hw : 0 < w) :
    action L w (v+t*x) r (b+t*y) = action L w v r b +
      t*L^2*(-v*x*(1+r^2)/w+x*r*b+v*r*y-w*b*y) -
      t^2/2*(L^2/w)*form r x (w*y) := by
  unfold action form
  field_simp
  <;> ring

theorem square {r : ℝ} (hr : |r| ≤ 1/2) (x y : ℝ) :
    (x^2+y^2)/2 ≤ form r x y := by
  have hh : 0 ≤ 1/2-r^2 := by nlinarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
  unfold form
  linarith [sq_nonneg (y-2*r*x),mul_nonneg hh (sq_nonneg x)]

theorem reserve {L w v r : ℝ} (hl : (1:ℝ)/2 ≤ w) (hu : w ≤ 2)
    (hv : |v| ≤ 1/2) (hr : |r| ≤ 1/2) (x y : ℝ) :
    L^2/32*(x^2+y^2) ≤ L^2*(1-v^2)/w*form r (x/w) y ∧
    L^2/32*(x^2+y^2) ≤ L^2/w*form r x (w*y) := by
  have hw : 0 < w := by linarith
  have ha : x^2/4 ≤ (x/w)^2 := by
    rw [div_pow,div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hu 2) (sq_nonneg x)]
  have hb : y^2/4 ≤ (w*y)^2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 2) (sq_nonneg y)]
  have hf : (x^2+y^2)/8 ≤ form r (x/w) y :=
    le_trans (by linarith [sq_nonneg y]) (square hr (x/w) y)
  have hg : (x^2+y^2)/8 ≤ form r x (w*y) :=
    le_trans (by linarith [sq_nonneg x]) (square hr x (w*y))
  have he : w/4 ≤ 1-v^2 := by nlinarith [(abs_le.mp hv).1,(abs_le.mp hv).2]
  have hi : L^2/4 ≤ L^2*(1-v^2)/w := (le_div_iff₀ hw).mpr
    (by linarith [mul_le_mul_of_nonneg_left he (sq_nonneg L)])
  have hj : L^2/4 ≤ L^2/w := (le_div_iff₀ hw).mpr
    (by linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg L),sq_nonneg L])
  rw [show L^2/32*(x^2+y^2)=L^2/4*((x^2+y^2)/8) by ring]
  exact ⟨mul_le_mul hi hf (by positivity) (by linarith [sq_nonneg L]),
    mul_le_mul hj hg (by positivity) (by positivity)⟩

theorem euler {L w r F G X Y : ℝ} (hL : 0 < L) (hw : 0 < w)
    (t : -L^2*X/w^3+L^2*r*(Y-r/w*X)/w^2+F=0)
    (b : -L^2*(Y-r/w*X)/w+G=0) :
    X = w^3/L^2*(F+r/w*G) ∧ Y = (r/w)*X+w/L^2*G := by
  field_simp at t b ⊢
  constructor
  · linear_combination -t-r*b
  · linear_combination -b
end Reference

end Floor

#print axioms Floor.Reference.action
#print axioms Floor.Reference.form
#print axioms Floor.Reference.velocity
#print axioms Floor.Reference.spatial
#print axioms Floor.Reference.square
#print axioms Floor.Reference.reserve
#print axioms Floor.Reference.euler
end SixBirdsBH.Closure.Smoothness.JTCollector
