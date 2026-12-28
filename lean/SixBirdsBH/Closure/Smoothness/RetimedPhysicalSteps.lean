import SixBirdsBH.Closure.Smoothness.RetimedOrderedPull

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

/-- The state and both tests are joint matrices. A step producing a
    fresh factor can have a different matrix size from its predecessor. -/
structure Sheet (D : Type) where
  basis : Type
  finite : Fintype basis
  dec : DecidableEq basis
  state : Square basis
  fields : D → Square basis

def record (ρ : Square R) (X : D → Square R) : Sheet D := ⟨R,inferInstance,inferInstance,ρ,X⟩

def Sheet.read (n : Sheet D) : Moments D :=
  letI := n.finite
  letI := n.dec
  view (eval n.state) n.fields

variable [Fintype D]

theorem relabeled (e : R ≃ J) (ρ : Square R) (X : D → Square R) :
    view (eval (relocate e ρ)) (relocate e ∘ X) = view (eval ρ) X := by
  refine congrArg₂ Moments.mk (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · change (relocate e (X i)*relocate e ρ).trace = _
    rw [← relocate_mul,relocate_trace]; rfl
  · change (relocate e (X i)*relocate e (X j)*relocate e ρ).trace = _
    rw [← relocate_mul,← relocate_mul,relocate_trace]; rfl

/-- Constructor arguments are local physical data. No preceding
    or following moment identity may be submitted to a step. -/
inductive MoveOn (D I : Type) [Fintype D] [Fintype I] :
    Sheet D → Sheet D → (Moments D → Moments D) → Type 1 where
  | linear {R : Type} [Fintype R] [DecidableEq R]
      (ρ : Square R) (X : D → Square R) (L : D → D → ℂ) :
      MoveOn D I (record ρ X) (record ρ (pull L X)) (transport L)
  | label {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (e : R ≃ J) (ρ : Square R) (X : D → Square R) :
      MoveOn D I (record ρ X) (record (relocate e ρ) (relocate e ∘ X)) id
  | unitary {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Square R) (V : CMatrix J R) (h : V*Vᴴ = 1) (h' : Vᴴ*V = 1)
      (Y : D → Square J) :
      MoveOn D I (record ρ (backward V Y)) (record (V*ρ*Vᴴ) Y) id
  | retired {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Square (R × J)) (X : D → Square R) (U : Square J) (h : Uᴴ*U = 1) :
      MoveOn D I (record ρ (other J ∘ X)) (record (afterUnit ρ U) (other J ∘ X)) id
  | writer {R : Type} [Fintype R] [DecidableEq R]
      (n : ℕ) (f : Qubit) (θ : ℝ) (ρ : Density (R × Qubit)) (s : Stage D I)
      (X : D → Square R) (F : I → Square (Pair n))
      (hf : ∀ i, (WholeRadiationChart.signal n).Vᴴ * F i * (WholeRadiationChart.signal n).V = 0)
      (hk : ∀ i j, (WholeRadiationChart.signal n).Vᴴ * (F i*F j) *
        (WholeRadiationChart.signal n).V = s.K i j • (1 : Square Qubit)) :
      MoveOn D I (record ρ.matrix (other Qubit ∘ X))
        (record (flowing n f θ ρ) (s.realized (other (Stock n) ∘ X) (bright n R ∘ F))) s.advance

theorem MoveOn.read {x y : Sheet D} {u : Moments D → Moments D}
    (m : MoveOn D I x y u) : y.read = u x.read := by
  cases m with
  | linear ρ X L => exact evaluate (eval ρ) X L
  | label e ρ X => exact relabeled e ρ X
  | unitary ρ V h h' Y => exact driven V h ρ Y
  | retired ρ X U h => exact detach_both ρ U h X
  | writer n f θ ρ s X F hf hk => exact running n f θ ρ s X F hf hk
end Live
end Source

#print axioms Source.Live.record
#print axioms Source.Live.Sheet.read
#print axioms Source.Live.relabeled
#print axioms Source.Live.MoveOn
#print axioms Source.Live.MoveOn.read
end SixBirdsBH.Closure.Smoothness.NarrowStation
