import SixBirdsBH.Closure.Smoothness.RetimedDetachedMoment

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

variable {D : Type}

/-- Retaining a different set of old tests changes both arguments
    together. The identity test permits an inhomogeneous displacement. -/
def restrictBoth (a : D → D) (v : Moments D) : Moments D :=
  ⟨v.one ∘ a,fun x y => v.two (a x) (a y)⟩

theorem reobserved (ρ : Square J) (X : D → Square J) (a : D → D) :
    view (eval ρ) (X ∘ a) = restrictBoth a (view (eval ρ) X) := rfl

/-- A trace of physical columns. The state size changes as stock is
    attached or put away. The observation indices on both sides of
    each constructor are computed from the actual matrices. A private
    dilation adds no common field row. -/
inductive History (D I : Type) [Fintype I] :
    List (Moments D → Moments D) → Moments D → Moments D → Prop where
  | start (x : Moments D) : History D I [] x x
  | write {R : Type} [Fintype R] [DecidableEq R]
      {l : List (Moments D → Moments D)} {b : Moments D}
      (n : ℕ) (f : Qubit) (θ : ℝ) (ρ : Density (R × Qubit)) (s : Stage D I)
      (X : D → Square R) (F : I → Square (Pair n))
      (hf : ∀ i, (WholeRadiationChart.signal n).Vᴴ * F i * (WholeRadiationChart.signal n).V = 0)
      (hk : ∀ i j, (WholeRadiationChart.signal n).Vᴴ * (F i*F j) *
        (WholeRadiationChart.signal n).V = s.K i j • (1 : Square Qubit))
      (prev : History D I l b (view (eval ρ.matrix) (other Qubit ∘ X))) :
      History D I (s.advance :: l) b
        (view (eval (flowing n f θ ρ)) (s.realized (other (Stock n) ∘ X) (bright n R ∘ F)))
  | retire {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      {l : List (Moments D → Moments D)} {b : Moments D}
      (ρ : Square (R × J)) (X : D → Square R) (U : Square J) (hu : Uᴴ * U = 1)
      (prev : History D I l b (view (eval ρ) (other J ∘ X))) :
      History D I l b (view (eval (afterUnit ρ U)) (other J ∘ X))
  | propagate {R : Type} [Fintype R] [DecidableEq R]
      {l : List (Moments D → Moments D)} {b : Moments D}
      (ρ : Square R) (X : D → Square R) (a : D → D)
      (prev : History D I l b (view (eval ρ) X)) :
      History D I (restrictBoth a :: l) b (view (eval ρ) (X ∘ a))

theorem computed {l : List (Moments D → Moments D)} {b y : Moments D}
    (h : History D I l b y) : y = l.foldr (fun q v => q v) b := by
  induction h with
  | start => rfl
  | write n f θ ρ s X F hf hk prev ih =>
    rw [running _ _ _ _ _ _ _ hf hk,ih]; rfl
  | retire ρ X U hu prev ih => rw [detach_both _ _ hu,ih]
  | propagate ρ X a prev ih => rw [reobserved,ih]; rfl

/-- The common contraction may use the entire tensor, including the
    trace. A residual that lies in the kernel of the price axes is
    retained. The lengths and dimensions of private steps may differ. -/
theorem contracted {W Y S : Type*} (l : S → List (Moments D → Moments D))
    (b : S → Moments D) (v : W → S → Moments D)
    (h : ∀ w x, History D I (l x) (b x) (v w x))
    (C : S → Moments D → Y) (j k : W) :
    (fun x => C x (v j x)) = fun x => C x (v k x) := by
  funext x
  exact congrArg (C x) ((computed (h j x)).trans (computed (h k x)).symm)
end Source

#print axioms Source.reobserved
#print axioms Source.computed
#print axioms Source.contracted
end SixBirdsBH.Closure.Smoothness.NarrowStation
