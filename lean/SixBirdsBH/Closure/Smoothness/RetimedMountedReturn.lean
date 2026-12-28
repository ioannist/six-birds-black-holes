import SixBirdsBH.Closure.Smoothness.RetimedMountedWord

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

theorem entering (ρ : Square R) (η : Density J) (X : D → Square R) :
    (record (ρ ⊗ₖ η.matrix) (other J ∘ X)).read = (record ρ X).read := by
  refine congrArg₂ Moments.mk (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · change ((X i ⊗ₖ (1 : Square J))*(ρ ⊗ₖ η.matrix)).trace = (X i*ρ).trace
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,η.trace_one,mul_one]
  · change ((X i ⊗ₖ (1 : Square J))*(X j ⊗ₖ (1 : Square J))*(ρ ⊗ₖ η.matrix)).trace =
      (X i*X j*ρ).trace
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.trace_kronecker,η.trace_one,mul_one]

def Balance.paid (l : Balance) := 0 < l.slack ∧ l.actual = l.reserved
variable {c : Cauchy S D I} {w : List (Command S)} {x y z u : Sheet D}
    {b d : List ℂ} {l l' : List Balance}

theorem Mounted.outcome (m : Mounted c w x y b l) (initial : List ℂ) :
    c.follow w x.read initial = (y.read,b ++ initial) ∧ ∀ e ∈ l, e.paid := by
  induction m generalizing initial with
  | finish x => simp [Cauchy.follow]
  | normal s ρ X r ih => exact ih initial
  | basis ρ V hV hu Y rest ih =>
    rw [← on_tests V hV ρ Y]
    exact ih initial
  | supply ρ η X r ih =>
    rw [← entering ρ η X]
    exact ih initial
  | power a w₀ k q ρ X rest ih =>
    have hp := Stroke.on_row a w₀ k q ρ X
    dsimp only at hp
    rw [← hp.1]
    refine ⟨(ih initial).1,fun e he => ?_⟩
    rcases List.mem_cons.mp he with h|h
    · subst e
      exact ⟨sub_pos.mpr hp.2.1,hp.2.2⟩
    · exact (ih initial).2 _ h
  | write s n f θ ρ X F hf hk rest ih =>
    have he := running n f θ ρ (c.writer s) X F hf hk
    simpa only [Cauchy.follow,Sheet.read,record,he] using ih initial
  | collect s ρ X m rest ih =>
    have hp := m.read
    rw [at_primal] at hp
    rw [Cauchy.follow, ← hp.1, ← hp.2, List.append_assoc, List.singleton_append]
    exact ih _

/-- Neither equal coordinate lists nor a matched-price oracle
are inputs. Two whole paths may have different private words,
placements and dimensions. They share the actual apparatus c,
the list of physical calls and only the incoming live forms. -/
theorem equal_source (r : Mounted c w x y b l) (s : Mounted c w z u d l')
    (h : x.read = z.read) :
    y.read = u.read ∧ b = d ∧ (∀ e ∈ l, e.paid) ∧ (∀ e ∈ l', e.paid) := by
  have hr := r.outcome []
  have hs := s.outcome []
  rw [h, hs.1,List.append_nil,List.append_nil,Prod.mk.injEq] at hr
  exact ⟨hr.1.1.symm,hr.1.2.symm,hr.2,hs.2⟩
end Live
end Source

#print axioms Source.Live.entering
#print axioms Source.Live.Balance.paid
#print axioms Source.Live.Mounted.outcome
#print axioms Source.Live.equal_source
end SixBirdsBH.Closure.Smoothness.NarrowStation
