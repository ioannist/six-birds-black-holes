import SixBirdsBH.Closure.Smoothness.RetimedRotatingRail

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

variable (n : ℕ) (f : Qubit) (θ : ℝ)

/-- Actual joint matrix during the writer, acting on the supplied stock.
    Every private leg of a previous failed or successful pick remains in R. -/
def flowing (ρ : Density (R × Qubit)) : Square (R × Stock n) :=
  let B := joint (memory n) R
  let U := (1 : Square R) ⊗ₖ during (TaggedRadiationContact.drive (source n f) (memory n)) θ
  U * (B * ρ.matrix * Bᴴ) * Uᴴ

theorem moving_state (ρ : Density (R × Qubit)) :
    let V := joint (transfer n f θ) R
    flowing n f θ ρ = V * ρ.matrix * Vᴴ := by
  intro V
  unfold flowing
  let B := joint (memory n) R
  let U := (1 : Square R) ⊗ₖ during (TaggedRadiationContact.drive (source n f) (memory n)) θ
  have he : V = U * B := by
    unfold V U B joint transfer moving
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rw [show TaggedRadiationContact.drive (source n f) (memory n) =
      TaggedRadiationContact.drive (memory n) (source n f) by
        unfold TaggedRadiationContact.drive; rw [add_comm]]
  rw [he,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc,U,B]

theorem moving_marginal (ρ : Density (R × Qubit)) (O : Square R) :
    eval (flowing n f θ ρ) (other (Stock n) O) = eval ρ.matrix (other Qubit O) := by
  let V := joint (transfer n f θ) R
  have hm : Vᴴ * other (Stock n) O * V = other Qubit O := by
    have hu : (transfer n f θ).Vᴴ * (transfer n f θ).V = 1 := (transfer n f θ).iso
    simp only [V,joint,other,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,hu]
  rw [moving_state]
  change (other (Stock n) O * (V*ρ.matrix*Vᴴ)).trace = (other Qubit O * ρ.matrix).trace
  rw [← Matrix.mul_assoc _ _ Vᴴ,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hm]

variable {D : Type}

theorem moving_past (ρ : Density (R × Qubit)) (X : D → Square R) :
    view (eval (flowing n f θ ρ)) (other (Stock n) ∘ X) =
    view (eval ρ.matrix) (other Qubit ∘ X) := by
  have hh (S : Type) [Fintype S] [DecidableEq S] (i j : D) :
      other S (X i) * other S (X j) = other S (X i*X j) := by
    rw [other,other,← Matrix.mul_kronecker_mul,Matrix.one_mul]; rfl
  refine congrArg₂ Moments.mk (funext fun i => moving_marginal n f θ ρ (X i)) ?_
  exact funext fun i => funext fun j => by
    simp only [Function.comp_apply,hh,moving_marginal]

theorem running (ρ : Density (R × Qubit)) (s : Stage D I)
    (X : D → Square R) (F : I → Square (Pair n))
    (hf : ∀ i, (WholeRadiationChart.signal n).Vᴴ * F i * (WholeRadiationChart.signal n).V = 0)
    (hk : ∀ i j, (WholeRadiationChart.signal n).Vᴴ * (F i*F j) *
      (WholeRadiationChart.signal n).V = s.K i j • (1 : Square Qubit)) :
    view (eval (flowing n f θ ρ)) (s.realized (other (Stock n) ∘ X) (bright n R ∘ F)) =
      s.advance (view (eval ρ.matrix) (other Qubit ∘ X)) := by
  rw [← moving_past n f θ,moving_state]
  refine Stage.pull s (prepared (transfer n f θ) ρ) _ _ ?_ ?_ ?_
  · intro i
    rw [total]
    exact old (X i) _
  · intro i
    have hx := at_transfer n f θ (F i) 0 (by rw [hf,zero_smul])
    simpa only [zero_smul] using lift_test (R:=R) (transfer n f θ) (rail n (F i)) 0 hx
  · intro i j
    simp only [Function.comp_apply,bright,rail,← Matrix.mul_kronecker_mul,Matrix.one_mul]
    exact lift_test (transfer n f θ) (rail n (F i*F j)) (s.K i j)
      (at_transfer n f θ (F i * F j) _ (hk i j))
end Source

#print axioms Source.moving_state
#print axioms Source.moving_marginal
#print axioms Source.moving_past
#print axioms Source.running
end SixBirdsBH.Closure.Smoothness.NarrowStation
