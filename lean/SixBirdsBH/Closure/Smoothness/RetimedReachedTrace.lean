import SixBirdsBH.Closure.Smoothness.RetimedProvision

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

attribute [local instance] Stroke.finite Stroke.decidable Menu.finite
variable {P : Type} {c : Cauchy S D I} {w v : List (Command S)} {x y z u : Sheet D}
    {b d : List ℂ} {l l' : List Balance} {f : List (P × Menu)}

def standby (m : Menu) (ρ : Density (R × J)) (A : Square J) : ℝ :=
  NormalProgramme.Powered.fuel A (actuator ρ).matrix m.reserve 0 +
    0*(eval ρ.matrix ((1 : Square R) ⊗ₖ A)).re

/-- Two prices for a busy slot (fuel and current), and the
same evaluation on the actual joint input for a dormant slot.
The only permitted gap is an actual path with NO motor charges. -/
inductive Deployed (c : Cauchy S D I) :
    List (P × Menu) → List (Command S) → Sheet D → Sheet D →
      List ℂ → List Balance → List (P × ℝ) → Type 1 where
  | finish (x : Sheet D) : Deployed c [] [] x x [] [] []
  | pass {g v w x y z b d l a}
      (between : Mounted c v x y b []) (rest : Deployed c g w y z d l a) :
      Deployed c g (v++w) x z (d++b) l a
  | off {g w z b l a} {R J : Type} [Fintype R] [DecidableEq R]
      [Fintype J] [DecidableEq J] (s : P) (m : Menu) (ρ : Density (R × J))
      (X : D → Square R) (A : Square J)
      (rest : Deployed c g w (record (afterUnit ρ.matrix (1 : Square J))
        (other J ∘ X)) z b l a) :
      Deployed c ((s,m)::g) w (record ρ.matrix (other J ∘ X)) z b l
        ((s,standby m ρ A)::a)
  | use {g w z b l a} {R : Type} [Fintype R] [DecidableEq R]
      (s : P) (m : Menu) (k : m.keys) (q : unitInterval)
      (ρ : Density (R × (m.motors k).cell)) (X : D → Square R)
      (rest : Deployed c g w (record (afterUnit ρ.matrix ((m.motors k).turn q))
        (other (m.motors k).cell ∘ X)) z b l a) :
      Deployed c ((s,m)::g) w (record ρ.matrix (other (m.motors k).cell ∘ X)) z b
        (Stroke.charge m.motors m.work k q ρ :: l)
        ((s,(Stroke.charge m.motors m.work k q ρ).actual)::a)

variable {a a' : List (P × ℝ)}

def Deployed.forget (r : Deployed c f w x y b l a) : Mounted c w x y b l := by
  induction r with
  | finish x => exact .finish x
  | pass between rest ih => exact between.append ih
  | off s m ρ X A rest ih =>
    rw [(idle_mass m ρ A).2.2] at ih
    exact ih
  | use s m k q ρ X rest ih => exact .power m.motors m.work k q ρ X ih

theorem Deployed.profile (r : Deployed c f w x y b l a) :
    a = f.map (fun x => (x.1,x.2.reserve)) := by
  induction r with
  | finish x => rfl
  | pass _ _ ih => exact ih
  | off s m ρ X A rest ih =>
    exact congrArg₂ List.cons (congrArg (Prod.mk s) (idle_mass m ρ A).2.1) ih
  | use s m k q ρ X rest ih =>
    have hp : (Stroke.charge m.motors m.work k q ρ).actual = m.reserve :=
      (Stroke.on_row m.motors m.work k q ρ X).2.2
    exact congrArg₂ List.cons (congrArg (Prod.mk s) hp) ih

theorem realized_source (r : Deployed c f w x y b l a) (s : Deployed c f w z u d l' a')
    (h : x.read = z.read) :
    y.read = u.read ∧ b = d ∧ a = a' ∧
    (∀ e ∈ l, e.paid) ∧ (∀ e ∈ l', e.paid) := by
  exact ⟨(equal_source r.forget s.forget h).1,(equal_source r.forget s.forget h).2.1,
    r.profile.trans s.profile.symm,(equal_source r.forget s.forget h).2.2⟩
end Live
end Source

#print axioms Source.Live.standby
#print axioms Source.Live.Deployed
#print axioms Source.Live.Deployed.forget
#print axioms Source.Live.Deployed.profile
#print axioms Source.Live.realized_source
end SixBirdsBH.Closure.Smoothness.NarrowStation
