import SixBirdsBH.Closure.Smoothness.RetimedNamedLadders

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

abbrev HeldTests (D : Type) := D ⊕ (Qubit × Bool)

/-- Simultaneous test chart immediately before disconnect.
The right summand has two annihilators (false) and their
adjoints (true) in the *all-sector* input. -/
def jointTests (X : D → Square R) (F : Qubit → Square J) :
    HeldTests D → Square (R × J) :=
  Sum.elim (other J ∘ X) (fun u =>
    (1 : Square R) ⊗ₖ (if u.2 then (F u.1)ᴴ else F u.1))

def keepTests (m : Moments (HeldTests D)) : Moments D :=
  ⟨fun i => m.one (.inl i), fun i j => m.two (.inl i) (.inl j)⟩

def heldBill (m : Moments (HeldTests D)) : ℂ :=
  1 + m.two (.inr (0,true)) (.inr (0,false))
    + m.two (.inr (1,true)) (.inr (1,false))

theorem seen_bill (ρ : Density (R × J)) (X : D → Square R) (F : Qubit → Square J) :
    heldBill (view (eval ρ.matrix) (jointTests X F)) =
    eval ρ.matrix ((1 : Square R) ⊗ₖ ladderPrice F) := by
  have he : eval ρ.matrix (1 : Square (R × J)) = 1 := by
    change ((1 : Square (R × J))*ρ.matrix).trace = 1
    rw [Matrix.one_mul,ρ.trace_one]
  simp only [heldBill,view,jointTests,Sum.elim_inr, if_true,Bool.false_eq_true,if_false,
    ladderPrice,Matrix.kronecker_add,Matrix.one_kronecker_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul,map_add,he]

/-- Pull both kinds of observation back through the normal chart
before discarding the two modes. The old density, two operators,
charge, and pulse cannot be set independently by the caller. -/
theorem named_detach (ρ : Density (R × J)) (U : Square J) (hu : Uᴴ*U = 1)
    (X : D → Square R) (F : Qubit → Square J) (h : Commute (ladderPrice F) U) :
    let τ := afterUnit ρ.matrix U
    let m := view (eval ρ.matrix) (jointTests X F)
    view (eval τ) (other J ∘ X) = keepTests m ∧
    eval τ ((1 : Square R) ⊗ₖ ladderPrice F) = heldBill m := by
  intro τ m
  exact ⟨detach_both _ _ hu _,(detach_held _ _ hu _ _ h).trans (seen_bill ρ X F).symm⟩

theorem writer_stays (n : ℕ) (f : Qubit) (θ : ℝ) :
    Commute (ladderPrice (writeDown n))
      (during (TaggedRadiationContact.drive (source n f) (memory n)) θ) := by
  rw [write_number]
  exact relay n f (argument θ)

theorem native_stays (n : ℕ) (f r : Qubit) (θ : ℝ) :
    Commute (ladderPrice (nativeDown n)) (during (OccupiedNativeInlet.A₁ n f r) θ) := by
  rw [native_number]
  exact harvest n f r (argument θ)
end Live
end Source

#print axioms Source.Live.jointTests
#print axioms Source.Live.keepTests
#print axioms Source.Live.heldBill
#print axioms Source.Live.seen_bill
#print axioms Source.Live.named_detach
#print axioms Source.Live.writer_stays
#print axioms Source.Live.native_stays
end SixBirdsBH.Closure.Smoothness.NarrowStation
