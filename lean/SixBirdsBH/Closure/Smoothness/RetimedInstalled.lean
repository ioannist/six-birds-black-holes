import SixBirdsBH.Closure.Smoothness.RetimedReadout
import SixBirdsBH.Closure.Smoothness.RetimedWriter
import SixBirdsBH.Closure.Smoothness.CalibratedCommands

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact CalibratedCommands
set_option synthInstance.maxSize 1300
variable {R : Type} [Fintype R] [DecidableEq R] (n : ℕ) (f : Qubit)

/-- Choose the center on every writer, at the same accuracy as the
comparison. This use of Issued does not assert support for a perturbed angle. -/
theorem center (p : Accuracy) :
    let A := TaggedRadiationContact.drive (source n f) (memory n)
    Issued p (fire A) (fire A) := by
  intro A
  have ha : A.IsHermitian := TaggedRadiationContact.selfAdj _ _
  rw [← PhysicalProcessor.nominal]
  exact Issued.spin A ha (-Real.pi/2) (-Real.pi/2) (by rw [sub_self,abs_zero]; exact (open_area p A ha (-Real.pi/2)).le)

def other (I : Type) [DecidableEq I] (O : Square R) := O ⊗ₖ (1 : Square I)

theorem marginal (ρ : Density (R × Qubit)) (O : Square R) :
    eval (issued n f ρ) (other (Stock n) O) = eval ρ.matrix (other Qubit O) := by
  let V := joint (source n f) R
  have he : issued n f ρ = V*ρ.matrix*Vᴴ := (TaggedRadiationContact.both n f ρ.matrix).2
  have hm : Vᴴ * other (Stock n) O * V = other Qubit O := by
    have hu : (source n f).Vᴴ * (source n f).V = 1 := (source n f).iso
    simp only [V,joint,other,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,hu]
  rw [he]
  change (other (Stock n) O * (V*ρ.matrix*Vᴴ)).trace = (other Qubit O * ρ.matrix).trace
  rw [← Matrix.mul_assoc _ _ Vᴴ,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hm]

variable {D I : Type} [Fintype I]

theorem past (ρ : Density (R × Qubit)) (X : D → Square R) :
    view (eval (issued n f ρ)) (other (Stock n) ∘ X) =
    view (eval ρ.matrix) (other Qubit ∘ X) := by
  have hh (J : Type) [Fintype J] [DecidableEq J] (i j : D) :
      other J (X i) * other J (X j) = other J (X i*X j) := by
    rw [other,other,← Matrix.mul_kronecker_mul,Matrix.one_mul]; rfl
  refine congrArg₂ Moments.mk (funext fun i => marginal n f ρ (X i)) ?_
  exact funext fun i => funext fun j => by
    simp only [Function.comp_apply,hh,marginal]

def bright (R : Type) [DecidableEq R] (F : Square (Pair n)) :=
  (1 : Square R) ⊗ₖ rail n F

/-- Apply the exact ladder tests to the actual emitted state, retaining
all of the old operators and both their positions in the ordered form. -/
theorem fed (ρ : Density (R × Qubit)) (s : Stage D I)
    (X : D → Square R) (F : I → Square (Pair n))
    (hf : ∀ i, (WholeRadiationChart.signal n).Vᴴ * F i * (WholeRadiationChart.signal n).V = 0)
    (hk : ∀ i j, (WholeRadiationChart.signal n).Vᴴ * (F i*F j) *
      (WholeRadiationChart.signal n).V = s.K i j • (1 : Square Qubit)) :
    view (eval (issued n f ρ)) (s.realized (other (Stock n) ∘ X) (bright n R ∘ F)) =
      s.advance (view (eval ρ.matrix) (other Qubit ∘ X)) := by
  rw [← past n f]
  refine Stage.pull s (writer n f ρ) _ _ ?_ ?_ ?_
  · intro i
    rw [total]
    exact old (X i) _
  · intro i
    simpa only [zero_smul] using lift_test (R:=R) (source n f) (rail n (F i)) 0
      (by rw [fresh,hf,zero_smul])
  · intro i j
    simp only [Function.comp_apply,bright,← Matrix.mul_kronecker_mul,Matrix.one_mul]
    exact lift_test (source n f) _ (s.K i j) (by rw [fresh_pair,hk])
end Source

#print axioms Source.center
#print axioms Source.marginal
#print axioms Source.past
#print axioms Source.fed
end SixBirdsBH.Closure.Smoothness.NarrowStation
