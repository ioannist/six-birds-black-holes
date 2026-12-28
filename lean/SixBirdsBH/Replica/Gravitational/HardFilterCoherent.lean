import SixBirdsBH.Replica.Gravitational.HardFilterExpansion

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {n : ℕ}

theorem finite_mix (f : Fin k → Act k G) (h : ∀ b, Realized (f b)) (s : Finset (Fin k)) :
    Realized (∑ b ∈ s, f b) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨[],fun _ => rfl⟩
  | @insert b s hb ih => rw [Finset.sum_insert hb]; exact (h b).sum ih

/-- Annihilators are conjugate linear in the packet. Nothing
requires the packets of the two supplied polynomials to be
orthogonal, distinct or independent. -/
def mixedWord (c : Fin n → Fin k → ℂ) : Word n → Act k G
  | [] => id
  | a::w => ∑ b, star (c a b) • (fun X => lower b (mixedWord c w X))

def mixed (c : Fin n → Fin k → ℂ) : Poly n → Act k G
  | [] => 0
  | (x,w)::l => x • mixedWord c w + mixed c l

theorem word_real (c : Fin n → Fin k → ℂ) (w : Word n) :
    Realized (mixedWord (G := G) c w) := by
  induction w with
  | nil => exact ⟨[(1,[])],fun X => by simp [mixedWord,applied,applyWord]⟩
  | cons a t ih =>
    rw [mixedWord]
    exact finite_mix _ (fun b => (ih.on_mode b).scale_by _) _

theorem common (c : Fin n → Fin k → ℂ) (P : Fin 2 → Poly n) :
    ∃ Q : Fin 2 → Poly k, ∀ i (X : Occ k → G), applied (Q i) X = mixed c (P i) X := by
  have he (l : Poly n) : Realized (mixed (G := G) c l) := by
    induction l with
    | nil => exact ⟨[],fun _ => rfl⟩
    | cons h t ih =>
      rcases h with ⟨a,w⟩
      rw [mixed]
      exact ((word_real _ _).scale_by _).sum ih
  exact Classical.skolem.mp fun i => he (P i)

#print axioms finite_mix
#print axioms mixedWord
#print axioms mixed
#print axioms word_real
#print axioms common
end SixBirdsBH.Replica.Gravitational.HardFilter
