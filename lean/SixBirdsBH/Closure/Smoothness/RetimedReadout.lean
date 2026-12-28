import SixBirdsBH.Closure.Smoothness.RetimedFresh

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

structure Moments (D : Type*) where
  one : D → ℂ
  two : D → D → ℂ

variable {D I : Type*} [Fintype I]

def view (φ : A →ₗ[ℂ] ℂ) (X : D → A) : Moments D :=
  ⟨fun i => φ (X i),fun i j => φ (X i*X j)⟩

/-- D contains all old linear tests including the identity.
Both placements use the same physical pullback. -/
structure Stage (D I : Type*) where
  old : D → D
  coeff : D → I → ℂ
  K : I → I → ℂ

def Stage.advance (s : Stage D I) (m : Moments D) : Moments D :=
  ⟨fun i => m.one (s.old i),fun i j =>
    m.two (s.old i) (s.old j)+pair (s.coeff i) (s.coeff j) s.K⟩

def Stage.realized (s : Stage D I) (X : D → A) (B : I → A) :=
  fun i => X (s.old i)+signal (s.coeff i) B

theorem Stage.pull (s : Stage D I) {φ : A →ₗ[ℂ] ℂ} (h : OnCode P φ)
    (X : D → A) (B : I → A) (hc : ∀ i, Commute P (X i))
    (hf : ∀ i, P*B i*P = 0) (hk : ∀ i j, P*(B i*B j)*P = s.K i j • P) :
    view φ (s.realized X B) = s.advance (view φ X) := by
  have hh (i j : D) := drive h B s.K hf hk (s.coeff i) (s.coeff j)
    (hc (s.old i)) (hc (s.old j))
  exact congrArg₂ Moments.mk (funext fun i => (hh i i).1)
    (funext fun i => funext fun j => (hh i j).2)

def run : List (Stage D I) → Moments D → Moments D
  | [], m => m
  | s::l,m => run l (s.advance m)

/-- The input at each physical contact may be a different joint
state including the archive and all detached registers. Only its
old observations are passed, never a conditional state. -/
inductive Execution (A : Type*) [Ring A] [Algebra ℂ A] :
    List (Stage D I) → Moments D → Moments D → Prop where
  | done (m : Moments D) : Execution A [] m m
  | hit {s : Stage D I} {l : List (Stage D I)} {m : Moments D}
      {φ : A →ₗ[ℂ] ℂ} {P : A} (h : OnCode P φ)
      (X : D → A) (B : I → A) (hc : ∀ i, Commute P (X i))
      (hf : ∀ i, P*B i*P = 0) (hk : ∀ i j, P*(B i*B j)*P = s.K i j • P)
      (rest : Execution A l (view φ (s.realized X B)) m) :
      Execution A (s::l) (view φ X) m

theorem same {l : List (Stage D I)} {m n : Moments D}
    (h : Execution A l m n) : n = run l m := by
  induction h with
  | done => rfl
  | hit h X B hc hf hk _ ih => rw [ih,Stage.pull _ h X B hc hf hk]; rfl

theorem common {l : List (Stage D I)} {m n o : Moments D}
    (h : Execution A l m n) (k : Execution A l m o) : n = o :=
  (same h).trans (same k).symm
end Source

#print axioms Source.Stage.pull
#print axioms Source.same
#print axioms Source.common
end SixBirdsBH.Closure.Smoothness.NarrowStation
