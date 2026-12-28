import SixBirdsBH.Closure.Smoothness.RetimedInstalledMass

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

variable {P : Type} {c : Cauchy S D I} {w : List (Command S)} {x y z u : Sheet D}
    {b d : List ℂ} {l l' : List Balance} {f : List (P × Menu)}

/-- The two incoming programmes can have a different number
of active strokes. All profiles, including the idle reserves,
remain in the output at each physical evaluation. -/
theorem installed_source (r : Mounted c w x y b l) (s : Mounted c w z u d l')
    (a : Installed P f l) (a' : Installed P f l') (h : x.read = z.read) :
    y.read = u.read ∧ b = d ∧ a.amounts = a'.amounts ∧
    (∀ e ∈ l, e.paid) ∧ (∀ e ∈ l', e.paid) := by
  obtain ⟨hu,hd,hp,hq⟩ := equal_source r s h
  exact ⟨hu,hd,a.actual.trans a'.actual.symm,hp,hq⟩

/-- An arbitrary physical test of the actual profile list.
Keep the support in the argument so unequal coframe weights
at different places cannot be interchanged. -/
theorem profile {V : Type*} (a : Installed P f l) (a' : Installed P f l')
    (test : List (P × ℝ) → V) :
    test a.amounts = test a'.amounts := by rw [a.actual,a'.actual]

theorem fine_guard (j : Fin 202) :
    let t := 1/2+(2*(j.val:ℝ)+1)/812
    4/12 < t ∧ t+1/812 < 1 := by
  have he : (j.val : ℝ) ≤ 201 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have : (0:ℝ) ≤ j.val := by positivity
  dsimp only
  constructor <;> linarith
end Live
end Source

#print axioms Source.Live.installed_source
#print axioms Source.Live.profile
#print axioms Source.Live.fine_guard
end SixBirdsBH.Closure.Smoothness.NarrowStation
