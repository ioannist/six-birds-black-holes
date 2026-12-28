import SixBirdsBH.Closure.Smoothness.RetimedReachedInsertion

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

open SixBirdsBH.Singularity.MatchedSource Scale
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ W : Type} {L : Filter Λ}
    {X : Type*}

/-- Continuum inputs are graph limits on the *primitive* ordered
pairings, on one reference history. Only the homogeneous term is
renormalized, and it must be combined with its counterterm before
any limit. The two switches are not supplied as limits. -/
def primitive (a : Pieces E) (i : Fin 11) : Form :=
  match i.val with
  | 0 => a.homogeneous-a.subtraction
  | 1 => a.C a.x a.y
  | 2 => a.D a.z a.w
  | 3 => a.C a.X a.Y
  | 4 => a.D a.Z a.U
  | 5 => a.C a.f a.Y
  | 6 => a.C a.X a.g
  | 7 => a.C a.f a.g
  | 8 => a.fixed
  | 9 => a.material
  | _ => a.acoustic

def combine (a : Fin 11 → ℝ) : Fin 8 → ℝ :=
  ![a 0,a 1+a 2,a 3-a 1,a 4-a 2,a 5+a 6+a 7,a 8,a 9,a 10]

theorem switch_return (C : E →ₗ[ℝ] E →ₗ[ℝ] Form) (x y X Y : E) :
    Source.switched C x y X Y = C X Y - C x y := by
  rw [← Source.fields C x y X Y]
  abel

theorem primitive_return (a : Pieces E) (i j : Fin 4) (k : Fin 8) :
    a.terms k i j = combine (fun z => primitive a z i j) k := by
  fin_cases k
  · rfl
  · rfl
  · exact congrArg (fun M : Form => M i j) (switch_return a.C a.x a.y a.X a.Y)
  · exact congrArg (fun M : Form => M i j) (switch_return a.D a.z a.w a.Z a.U)
  · rfl
  · rfl
  · rfl
  · rfl

theorem combine_limit (a : Λ → Fin 11 → ℝ) (b : Fin 11 → ℝ)
    (h : ∀ i, Tendsto (fun u => a u i) L (𝓝 (b i))) (k : Fin 8) :
    Tendsto (fun u => combine (a u) k) L (𝓝 (combine b k)) := by
  fin_cases k
  · exact h 0
  · exact (h 1).add (h 2)
  · exact (h 3).sub (h 1)
  · exact (h 4).sub (h 2)
  · exact ((h 5).add (h 6)).add (h 7)
  · exact h 8
  · exact h 9
  · exact h 10
end Live
end Source

#print axioms Source.Live.primitive
#print axioms Source.Live.combine
#print axioms Source.Live.switch_return
#print axioms Source.Live.primitive_return
#print axioms Source.Live.combine_limit
end SixBirdsBH.Closure.Smoothness.NarrowStation
