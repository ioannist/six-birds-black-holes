import SixBirdsBH.Closure.Smoothness.RetimedReadout
import SixBirdsBH.Singularity.MatchedSourceWeak

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource MeasureTheory
variable {X D I W V : Type*} [Fintype I]

/-- At each evaluation point use the actual preceding drives on
its causal past. The test can contract the entire ordered two-point
form and include the common physical subtraction and support costs. -/
theorem one_source (s : X → List (Stage D I)) (m : X → Moments D)
    (n : W → X → Moments D)
    (e : ∀ b x, Execution A (s x) (m x) (n b x)) (C : X → Moments D → Form)
    (b k : W) : (fun x => C x (n b x)) = fun x => C x (n k x) := by
  funext x
  exact congrArg (C x) (common (e b x) (e k x))

/-- The Ward equations below are for the unconditioned known action.
The required force equality, including fronts, is a consequence. -/
theorem shared_force [MeasurableSpace X] {μ : Measure X}
    (s : X → List (Stage D I)) (m : X → Moments D)
    (n : W → X → Moments D)
    (e : ∀ b x, Execution A (s x) (m x) (n b x)) (C : X → Moments D → Form)
    {g j R : X → Form} {p w : X → ℝ} {κ : ℝ} (δ : V → X → Form)
    (hi : ∀ x, j x * g x = 1) (hk : κ ≠ 0) (b : W)
    (ht : ∀ v, Integrable (fun x => pairs (w x) (δ v x) (C x (n b x))) μ)
    (hs : ∀ v, Integrable (fun x => pairs (w x) (δ v x)
      (tensor g j R (fun y => C y (n b y)) κ p x)) μ)
    (hb : ∀ v, weak μ w (δ v) (ein g j R) = 0)
    (J : W → V → ℝ)
    (hw : ∀ k v, weak μ w (δ v) (fun x => C x (n k x)) = J k v) :
    ∀ k, J k = J b ∧ ∀ v,
      weak μ w (δ v) (tensor g j R (fun x => C x (n b x)) κ p) = -J k v := by
  have hh := forces (T:=fun y => C y (n b y)) δ hi hk ht hs hb (J b) (hw b)
  intro k
  have he : J k = J b := by
    funext v
    rw [← hw k,← hw b,one_source s m n e C k b]
  exact ⟨he,by rw [he]; exact hh⟩
end Source

#print axioms Source.one_source
#print axioms Source.shared_force
end SixBirdsBH.Closure.Smoothness.NarrowStation
