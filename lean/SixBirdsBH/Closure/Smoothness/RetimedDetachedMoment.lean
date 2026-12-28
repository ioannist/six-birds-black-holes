import SixBirdsBH.Closure.Smoothness.RetimedRotatingMoment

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

/-- Retire only factors on which neither old leg is supported. Work in
    the complete joint dilation, before restriction to the old algebra. -/
def afterUnit (ρ : Square (R × J)) (U : Square J) : Square (R × J) :=
  let V := (1 : Square R) ⊗ₖ U
  V * ρ * Vᴴ

theorem detach_both (ρ : Square (R × J)) (U : Square J) (h : Uᴴ * U = 1)
    (X : D → Square R) :
    view (eval (afterUnit ρ U)) (other J ∘ X) =
    view (eval ρ) (other J ∘ X) := by
  refine congrArg₂ Moments.mk (funext fun i => detach ρ (X i) U h) ?_
  refine funext fun i => funext fun j => ?_
  change eval (afterUnit ρ U) (other J (X i) * other J (X j)) = _
  have hx : other J (X i) * other J (X j) = other J (X i * X j) := by
    rw [other,other,← Matrix.mul_kronecker_mul,Matrix.one_mul]; rfl
  simp only [Function.comp_apply,hx]
  exact detach ρ (X i * X j) U h

/-- An occupation test can stay on the retired stock only when its
    own conservation law has been paid. -/
theorem detach_held (ρ : Square (R × J)) (U : Square J) (h : Uᴴ * U = 1)
    (X : Square R) (Y : Square J) (hy : Commute Y U) :
    eval (afterUnit ρ U) (X ⊗ₖ Y) = eval ρ (X ⊗ₖ Y) := by
  let V := (1 : Square R) ⊗ₖ U
  have hh : Vᴴ * (X ⊗ₖ Y) * V = X ⊗ₖ Y := by
    rw [show V = (1 : Square R) ⊗ₖ U from rfl,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one,Matrix.mul_assoc,hy.eq,← Matrix.mul_assoc,
      h,Matrix.one_mul]
  change ((X ⊗ₖ Y) * (V * ρ * Vᴴ)).trace = ((X ⊗ₖ Y) * ρ).trace
  rw [← Matrix.mul_assoc _ _ Vᴴ,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hh]

theorem pickup (n : ℕ) (f : Qubit) (θ : ℝ) (ρ : Square (R × Stock n))
    (X : D → Square R) (Z : Square R) :
    let U := during (TaggedRadiationContact.drive (source n f) (memory n)) θ
    view (eval (afterUnit ρ U)) (other _ ∘ X) = view (eval ρ) (other _ ∘ X) ∧
    eval (afterUnit ρ U) (Z ⊗ₖ price (stockN n)) = eval ρ (Z ⊗ₖ price (stockN n)) := by
  intro U
  have h : Uᴴ * U = 1 := any_angle _ (selfAdj _ _) θ
  exact ⟨detach_both ρ U h X,detach_held ρ U h Z _ (relay n f (argument θ))⟩

theorem native_pickup (n : ℕ) (f r : Qubit) (θ : ℝ)
    (ρ : Square (R × OccupiedNativeInlet.Tagged n)) (X : D → Square R) (Z : Square R) :
    let U := during (OccupiedNativeInlet.A₁ n f r) θ
    let W := price (fun x : OccupiedNativeInlet.Tagged n => OccupiedNativeInlet.energy x.1)
    view (eval (afterUnit ρ U)) (other _ ∘ X) = view (eval ρ) (other _ ∘ X) ∧
    eval (afterUnit ρ U) (Z ⊗ₖ W) = eval ρ (Z ⊗ₖ W) := by
  intro U W
  have h : Uᴴ * U = 1 := any_angle _ (OccupiedContact.hermitian _ _) θ
  exact ⟨detach_both ρ U h X,detach_held ρ U h Z _ (harvest n f r (argument θ))⟩
end Source

#print axioms Source.detach_both
#print axioms Source.detach_held
#print axioms Source.pickup
#print axioms Source.native_pickup
end SixBirdsBH.Closure.Smoothness.NarrowStation
