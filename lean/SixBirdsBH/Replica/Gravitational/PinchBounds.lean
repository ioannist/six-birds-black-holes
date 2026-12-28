import SixBirdsBH.Replica.Gravitational.PinchJointMeasure
import SixBirdsBH.Replica.Gravitational.PinchDecay

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set BohrThermalEmissionContinuumReturn
open SourceLimit hiding X
variable {l : ℝ} (h : 0 < l)

open Polynomial BohrBeyEquilibrium
variable {u v f g p y : ℝ[X]} {n m : ℕ}

def fades (l : ℝ) (x : Alg) :=
  Tendsto (fun m => state (canonicalHeatQ l)
    (star (power (rate l) x m) * power (rate l) x m)) atTop (𝓝 0)

include h in
theorem field_fades : fades l (Sym B) := by
  have he : form (canonicalHeatQ l) (Sym B) = T l (nativeK h) :=
    funext fun u => funext (insertion h u)
  unfold fades
  simp only [squared (heat_ok h),he]
  exact vanish h (nativeK h).continuous

include h in
theorem centered_fades (hp : Project (canonicalHeatQ l) p y) :
    fades l (error p y) := by
  unfold fades
  refine squeeze_zero (fun m => positive (heat_ok h) _)
    (dominated (heat_ok h) hp (rate l)) ?_
  rw [joint_measure h]
  exact vanish h (shared h p).continuous

#print axioms field_fades
#print axioms centered_fades
end SixBirdsBH.Replica.Gravitational.Pinch
