import SixBirdsBH.Replica.Gravitational.ControlledMMDrivenWord

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

/-- The polar creation/removal law on the actual background.
O may include previously emitted polarization indices. -/
structure Frame (I B O : Type) [DecidableEq I] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup O] [Module ℂ O] where
  make : I → B →ₗ[ℂ] O
  undo : I → O →ₗ[ℂ] B
  sew : ∀ i j x, undo i (make j x) = if i = j then x else 0

variable {B O D : Type} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup O] [Module ℂ O] [AddCommGroup D] [Module ℂ D]

def applyTo (U : CMatrix I I) (x : I → B) (i : I) := ∑ j, U i j • x j

omit [DecidableEq I] in
theorem product (U V : CMatrix I I) (x : I → B) :
    applyTo U (applyTo V x) = applyTo (U * V) x := by
  funext i
  simp only [applyTo,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

namespace Frame
variable (f : Frame I B O)

def pack (x : I → B) := ∑ i, f.make i (x i)

/-- The native sum Bᵢ Uᵢⱼ Aⱼ*, not its action on selected inputs. -/
def native (g : Frame I B D) (U : CMatrix I I) (z : O) :=
  ∑ i, ∑ j, U i j • g.make i (f.undo j z)

theorem read (x : I → B) (i : I) : f.undo i (f.pack x) = x i := by
  simp [pack,map_sum,f.sew]

theorem agreement (g : Frame I B D) (U : CMatrix I I) (x : I → B) :
    f.native g U (f.pack x) = g.pack (applyTo U x) := by
  unfold native
  simp_rw [f.read]
  simp [pack,applyTo,map_sum]

/-- At the last clock only the old removal operator occurs.
There is no creation on the empty sector. -/
def remove (U : CMatrix I I) (z : O) (i : I) := ∑ j, U i j • f.undo j z

theorem empty (U : CMatrix I I) (x : I → B) :
    f.remove U (f.pack x) = applyTo U x := by
  funext i
  simp [remove,f.read,applyTo]

theorem real_pulse (g : Frame I B D) (U : CMatrix I I) (hu : Uᴴ*U = 1)
    {κ : ℝ} (hk : 0 < κ) (x : I → B) :
    f.native g U (f.pack x) = g.pack (applyTo (exitAt U κ) x) ∧
    f.remove U (f.pack x) = applyTo (exitAt U κ) x := by
  rw [(exact_pulse U hu hk).2.1]
  exact ⟨f.agreement g U x,f.empty U x⟩
end Frame

#print axioms Frame
#print axioms applyTo
#print axioms product
#print axioms Frame.pack
#print axioms Frame.native
#print axioms Frame.read
#print axioms Frame.agreement
#print axioms Frame.remove
#print axioms Frame.empty
#print axioms Frame.real_pulse
end SixBirdsBH.Replica.Gravitational.ControlledMM
