import SixBirdsBH.Closure.Smoothness.RetimedDatedCharge
import SixBirdsBH.Closure.Smoothness.RetimedDatedPickup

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

attribute [local instance] Stroke.finite Stroke.decidable

/-- Each paid stage retains its actual debit, work and preinstalled
reserve. The first entry must be strictly positive. -/
structure Balance where
  slack : ℝ
  actual : ℝ
  reserved : ℝ

def Stroke.charge {K : Type} [Fintype K] (a : K → Stroke) (w : ℝ) (k : K)
    (q : unitInterval) (ρ : Density (R × (a k).cell)) : Balance :=
  let p := stockMass a w
  ⟨(a k).debit q p ρ - |w|,(a k).total q p ρ,p⟩

/-- A common physical preimage map is fixed before a placement.
The support chart can vary with the placement. In particular
a private generator can run on a different dimensional register.
Every successor starts at the matrix produced by its predecessor.
The index of the word carries only the issued *physical* letters.
There are no coordinate arrays or bills to choose afterwards. -/
inductive Mounted (c : Cauchy S D I) :
    List (Command S) → Sheet D → Sheet D → List ℂ → List Balance → Type 1 where
  | finish (x : Sheet D) : Mounted c [] x x [] []
  | normal {w y b l} {R : Type} [Fintype R] [DecidableEq R]
      (s : S) (ρ : Square R) (X : D → Square R)
      (rest : Mounted c w (record ρ (X ∘ c.old s)) y b l) :
      Mounted c (.normal s :: w) (record ρ X) y b l
  | basis {w y b l} {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Square R) (V : CMatrix J R) (hV : V*Vᴴ = 1) (hu : Vᴴ*V = 1)
      (Y : D → Square J) (rest : Mounted c w (record (V*ρ*Vᴴ) Y) y b l) :
      Mounted c w (record ρ (backward V Y)) y b l
  | supply {w y b l} {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Square R) (η : Density J) (X : D → Square R)
      (rest : Mounted c w (record (ρ ⊗ₖ η.matrix) (other J ∘ X)) y b l) :
      Mounted c w (record ρ X) y b l
  | power {w y b l} {R K : Type} [Fintype R] [DecidableEq R] [Fintype K]
      (a : K → Stroke) (w₀ : ℝ) (k : K) (q : unitInterval)
      (ρ : Density (R × (a k).cell)) (X : D → Square R)
      (rest : Mounted c w (record (afterUnit ρ.matrix ((a k).turn q))
        (other (a k).cell ∘ X)) y b l) :
      Mounted c w (record ρ.matrix (other (a k).cell ∘ X)) y b
        (Stroke.charge a w₀ k q ρ :: l)
  | write {w y b l} {R : Type} [Fintype R] [DecidableEq R]
      (s : S) (n : ℕ) (f : Qubit) (θ : ℝ) (ρ : Density (R × Qubit))
      (X : D → Square R) (F : I → Square (Pair n))
      (hf : ∀ i, (WholeRadiationChart.signal n).Vᴴ * F i * (WholeRadiationChart.signal n).V = 0)
      (hk : ∀ i j, (WholeRadiationChart.signal n).Vᴴ * (F i*F j) *
        (WholeRadiationChart.signal n).V = c.kernel i j • (1 : Square Qubit))
      (rest : Mounted c w (record (flowing n f θ ρ)
        ((c.writer s).realized (other (Stock n) ∘ X) (bright n R ∘ F))) y b l) :
      Mounted c (.write s :: w) (record ρ.matrix (other Qubit ∘ X)) y b l
  | collect {w z y b l v} {R : Type} [Fintype R] [DecidableEq R]
      (s : S) (ρ : Square R) (X : D → Square R)
      (m : Receipt D (record ρ (X ∘ c.whole s)) z v)
      (rest : Mounted c w z y b l) :
      Mounted c (.collect s :: w) (record ρ X) y (b ++ [v]) l
end Live
end Source

#print axioms Source.Live.Stroke.charge
#print axioms Source.Live.Mounted
end SixBirdsBH.Closure.Smoothness.NarrowStation
