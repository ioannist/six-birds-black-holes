import SixBirdsBH.Closure.Smoothness.RetimedOccupiedFuel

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

variable [Fintype D]

/-- Pull the held cost through the very same normal transformation
    as the two retained field tests. The last row is conserved on all
    occupations including the unselected fallback sector. -/
theorem hold_after (V : CMatrix (R × J) I) (hV : V*Vᴴ = 1) (ρ : Square I)
    (U : Square J) (hu : Uᴴ*U = 1) (X : D → Square R)
    (Z : Square R) (Q : Square J) (hQ : Commute Q U) :
    let τ := afterUnit (V*ρ*Vᴴ) U
    view (eval τ) (other J ∘ X) =
      view (eval ρ) (backward V (other J ∘ X)) ∧
    eval τ (Z ⊗ₖ Q) = eval ρ (Vᴴ*(Z ⊗ₖ Q)*V) := by
  intro τ
  exact ⟨(detach_both _ _ hu X).trans (driven _ hV _ _),
    (detach_held _ _ hu Z Q hQ).trans (sees V ρ _)⟩

theorem writer_pickup (n : ℕ) (f : Qubit) (θ : ℝ)
    (V : CMatrix (R × Stock n) I) (hV : V*Vᴴ = 1)
    (ρ : Square I) (X : D → Square R) (Z : Square R) :
    let τ := afterUnit (V*ρ*Vᴴ)
      (during (TaggedRadiationContact.drive (source n f) (memory n)) θ)
    view (eval τ) (other _ ∘ X) =
      view (eval ρ) (backward V (other _ ∘ X)) ∧
    eval τ (Z ⊗ₖ price (stockN n)) =
      eval ρ (Vᴴ*(Z ⊗ₖ price (stockN n))*V) :=
  hold_after V hV ρ _ (any_angle _ (selfAdj _ _) θ) X Z _ (relay n f (argument θ))

theorem station_pickup (n : ℕ) (f r : Qubit) (θ : ℝ)
    (V : CMatrix (R × OccupiedNativeInlet.Tagged n) I) (hV : V*Vᴴ = 1)
    (ρ : Square I) (X : D → Square R) (Z : Square R) :
    let τ := afterUnit (V*ρ*Vᴴ) (during (OccupiedNativeInlet.A₁ n f r) θ)
    let Q := price (fun x : OccupiedNativeInlet.Tagged n => OccupiedNativeInlet.energy x.1)
    view (eval τ) (other _ ∘ X) =
      view (eval ρ) (backward V (other _ ∘ X)) ∧
    eval τ (Z ⊗ₖ Q) = eval ρ (Vᴴ*(Z ⊗ₖ Q)*V) :=
  hold_after V hV ρ _ (any_angle _ (OccupiedContact.hermitian _ _) θ) X Z _
    (harvest n f r (argument θ))
end Live
end Source

#print axioms Source.Live.hold_after
#print axioms Source.Live.writer_pickup
#print axioms Source.Live.station_pickup
end SixBirdsBH.Closure.Smoothness.NarrowStation
