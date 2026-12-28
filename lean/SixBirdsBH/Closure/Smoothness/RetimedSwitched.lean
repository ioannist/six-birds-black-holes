import SixBirdsBH.Closure.Smoothness.RetimedReadout
import SixBirdsBH.Singularity.MatchedSourceExterior

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Difference from the unedited propagation, before taking
any components. Both orders and the two-changed block. -/
def switched (C : E →ₗ[ℝ] E →ₗ[ℝ] Form) (x y X Y : E) :=
  C (X-x) y + C x (Y-y) + C (X-x) (Y-y)

theorem fields (C : E →ₗ[ℝ] E →ₗ[ℝ] Form) (x y X Y : E) :
    C x y + switched C x y X Y = C X Y := by
  simp only [switched,map_sub,LinearMap.sub_apply]
  abel

/-- Two separately varied species. The same homogeneous term H,
local subtraction P, actual F/D rank G and other known contributions Z
stand on both sides. No cross term with the old mate has been dropped. -/
theorem counted (C D : E →ₗ[ℝ] E →ₗ[ℝ] Form)
    (x y X Y z w Z W : E) (H P G B : Form) :
    (H-P)+(C x y+D z w) + switched C x y X Y + switched D z w Z W + G + B =
      (H-P)+C X Y+D Z W+G+B := by
  rw [← fields C x y X Y,← fields D z w Z W]
  abel

/-- The newer finite displacement at F/D acts on the changed
bypass. Split it after the smooth change, not at the original mate. -/
theorem rank (C : E →ₗ[ℝ] E →ₗ[ℝ] Form) (x y X Y f g : E) :
    C x y + switched C x y X Y + (C f Y + C X g + C f g) = C (X+f) (Y+g) := by
  rw [fields]
  simp only [map_add,LinearMap.add_apply]
  abel
end Source

#print axioms Source.fields
#print axioms Source.counted
#print axioms Source.rank
end SixBirdsBH.Closure.Smoothness.NarrowStation
