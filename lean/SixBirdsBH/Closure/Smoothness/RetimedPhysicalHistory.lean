import SixBirdsBH.Closure.Smoothness.RetimedDatedCosts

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

open SixBirdsBH.Singularity.MatchedSource Scale
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ W : Type} {L : Filter Λ}
    {X : Type*}
variable {Y P : Type}

theorem primitive_cost (z : Pieces E) (t : Form) :
    primitive (addCost z t) 9 = z.material + t := rfl

theorem finite_cost {n : ℕ} (a : Λ → Fin n → ℝ × Form)
    (b : Fin n → ℝ × Form) (i j : Fin 4)
    (hp : ∀ k, Tendsto (fun r => (a r k).1) L (𝓝 (b k).1))
    (hf : ∀ k, Tendsto (fun r => (a r k).2 i j) L (𝓝 ((b k).2 i j))) :
    Tendsto (fun r => (∑ k, fee (a r k)) i j) L (𝓝 ((∑ k, fee (b k)) i j)) := by
  simp only [Matrix.sum_apply,fee,Matrix.smul_apply,smul_eq_mul]
  exact tendsto_finset_sum _ (fun k _ => (hp k).mul (hf k))

/-- The regulator limit used in both regions and in the balance
law. It requires no limit on a total charge, a sum over supports,
any changed switch, or any of the other settings. -/
def HistoryAt.fromPhysical (calls : Y → List (Command S)) (N : Y → ℕ)
    (sites : ∀ x, Fin (N x) → P) (w : W)
    (b : Λ → ∀ x, Bench W (calls x) (sites x)) (z : Y → Pieces E)
    (t : ∀ x, Fin (pickups (calls x) + N x) → ℝ × Form)
    (hb : ∀ x u i j, Tendsto (fun r =>
      primitive ((b r x).expose.bare w) u i j) L (𝓝 (primitive (z x) u i j)))
    (hp : ∀ x k, Tendsto (fun r => ((b r x).item w k).1) L (𝓝 (t x k).1))
    (hf : ∀ x k i j, Tendsto (fun r => ((b r x).item w k).2 i j) L
      (𝓝 ((t x k).2 i j))) : HistoryAt Y W Λ E L where
  mask r x := (b r x).expose
  model x := addCost (z x) (∑ k, fee (t x k))
  ref := w
  graph x u i j := by
    simp_rw [Bench.book]
    fin_cases u
    · exact hb x 0 i j
    · exact hb x 1 i j
    · exact hb x 2 i j
    · exact hb x 3 i j
    · exact hb x 4 i j
    · exact hb x 5 i j
    · exact hb x 6 i j
    · exact hb x 7 i j
    · exact hb x 8 i j
    · exact (hb x 9 i j).add (finite_cost (fun r => (b r x).item w)
        (t x) i j (hp x) (fun k => hf x k i j))
    · exact hb x 10 i j
end Live
end Source

#print axioms Source.Live.primitive_cost
#print axioms Source.Live.finite_cost
#print axioms Source.Live.HistoryAt.fromPhysical
end SixBirdsBH.Closure.Smoothness.NarrowStation
