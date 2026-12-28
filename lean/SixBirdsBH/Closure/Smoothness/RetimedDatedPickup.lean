import SixBirdsBH.Closure.Smoothness.RetimedNamedSource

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

theorem on_tests (V : CMatrix J R) (hV : V*Vᴴ = 1) (ρ : Square R) (Y : D → Square J) :
    (record (V*ρ*Vᴴ) Y).read = (record ρ (backward V Y)).read := by
  refine congrArg₂ Moments.mk (funext fun i => sees V ρ (Y i)) ?_
  funext i j
  have he := driven V hV ρ (fun b : Bool => if b then Y i else Y j)
  exact congrArg (fun z => z.two true false) he

/-- A pickup on its named input chart. Unitary changes of chart
are evaluated on the *whole* two-operator preimage. -/
inductive Receipt (D : Type) : Sheet (HeldTests D) → Sheet D → ℂ → Type 1 where
  | pulse {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Density (R × J)) (X : D → Square R)
      (F : Qubit → Square J) (U : Square J) (hu : Uᴴ*U = 1)
      (h : Commute (ladderPrice F) U) :
      Receipt D (record ρ.matrix (jointTests X F))
        (record (afterUnit ρ.matrix U) (other J ∘ X))
        (eval (afterUnit ρ.matrix U) ((1 : Square R) ⊗ₖ ladderPrice F))
  | change {R J : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
      (ρ : Square R) (V : CMatrix J R) (hV : V*Vᴴ = 1) (hu : Vᴴ*V = 1)
      (Y : HeldTests D → Square J) {y : Sheet D} {v : ℂ}
      (next : Receipt D (record (V*ρ*Vᴴ) Y) y v) :
      Receipt D (record ρ (backward V Y)) y v

theorem Receipt.read {x : Sheet (HeldTests D)} {y : Sheet D} {v : ℂ}
    (m : Receipt D x y v) :
    y.read = keepTests x.read ∧ v = heldBill x.read := by
  induction m with
  | pulse ρ X F U hu h => exact named_detach ρ U hu X F h
  | change ρ V hV hu Y u ih =>
    have he : (record (V*ρ*Vᴴ) Y).read = (record ρ (backward V Y)).read :=
      on_tests V hV ρ Y
    rwa [← he]

def taggedReceipt (n : ℕ) (f : Qubit) (θ : ℝ)
    (ρ : Density (R × Stock n)) (X : D → Square R) :=
  Receipt.pulse ρ X (writeDown n)
    (during (TaggedRadiationContact.drive (source n f) (memory n)) θ)
    (any_angle _ (selfAdj _ _) θ) (writer_stays n f θ)

def inletReceipt (n : ℕ) (f r : Qubit) (θ : ℝ)
    (ρ : Density (R × OccupiedNativeInlet.Tagged n)) (X : D → Square R) :=
  Receipt.pulse ρ X (nativeDown n) (during (OccupiedNativeInlet.A₁ n f r) θ)
    (any_angle _ (OccupiedContact.hermitian _ _) θ) (native_stays n f r θ)
end Live
end Source

#print axioms Source.Live.on_tests
#print axioms Source.Live.Receipt
#print axioms Source.Live.Receipt.read
#print axioms Source.Live.taggedReceipt
#print axioms Source.Live.inletReceipt
end SixBirdsBH.Closure.Smoothness.NarrowStation
