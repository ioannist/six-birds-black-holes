import SixBirdsBH.Replica.Gravitational.FermionSelect
import SixBirdsBH.Replica.Gravitational.FermionPhysical
import SixBirdsBH.Replica.Gravitational.FermionProducts

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


open Set ProbabilityTheory


variable (Q : Fin 2 → Fin 2 → ℝ)
  (hQ : ∀ i j, Q i j ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i j, Q i j = Q j i)

variable {N p : ℕ → ℕ} {l : ℝ}

def Available (N p : ℕ → ℕ) (X : ∀ i, Fin 2 → Mat (N i)) :=
  ∃ g : ∀ i c, MajoranaSupport (N i) (degree (p i) c) → ℝ,
    ∀ i c, X i c = raw (N i) (degree (p i) c) (g i c)

structure Frozen (N p : ℕ → ℕ) (Q : Fin 2 → Fin 2 → ℝ) (X : ∀ i, Fin 2 → Mat (N i)) : Prop where
  legal : Available N p X
  adj : ∀ i c, (X i c)ᴴ = X i c
  moments : ∀ w, Tendsto (fun i => law (X i) w) atTop (𝓝 (target Q w))

/- The selected arrays are deterministic elements of the original
two real coupling spaces. There is no remaining average over spins. -/
include hQ hs in
theorem freeze (s : Sizes N p l) : ∃ X, Frozen N p Q X := by
  classical
  obtain ⟨H,hH,ht⟩ := dense Q hQ hs
  have hd (j) : ∀ᶠ i in atTop,
      Realizes (degree (p i)) (Finset.univ : Finset (MajoranaLabel (N i))) (H j) := by
    obtain ⟨m,hm⟩ := hH j
    filter_upwards [enough s m] with i hi
    exact hm _ _ hi
  obtain ⟨r,hr,hg⟩ := slow _ hd
  have hx (i) : ∃ L : Fin 2 → Mat (N i),
      (∀ c, L c ∈ grade Finset.univ (degree (p i) c)) ∧
      (Realizes (degree (p i)) (Finset.univ : Finset (MajoranaLabel (N i))) (H (r i)) →
        law L = H (r i)) := by
    by_cases h : Realizes (degree (p i)) (Finset.univ : Finset (MajoranaLabel (N i))) (H (r i))
    · obtain ⟨L,hl,_,he⟩ := h
      exact ⟨L,hl,fun _ => he⟩
    exact ⟨fun _ => 0,fun c => (grade _ _).zero_mem,fun hh => (h hh).elim⟩
  choose X hx he using hx
  refine ⟨X,?_,?_,?_⟩
  · have hh (i c) : ∃ g, raw (N i) (degree (p i) c) g = X i c := by
      exact normalized (by have := s.space i;unfold degree;split <;> omega) (hx i c)
    choose g h using hh
    exact ⟨g,fun i c => (h i c).symm⟩
  · intro i c
    refine selfAdjoint ?_ (hx i c)
    unfold degree;split
    · exact s.even _
    exact even_two_mul _
  have hn : Tendsto (fun i => law (X i)) atTop (𝓝 (target Q)) :=
    (ht.comp hr).congr' (hg.mono fun i hi => (he i hi).symm)
  exact tendsto_pi_nhds.mp hn

#print axioms freeze
end SixBirdsBH.Replica.Gravitational.Fermion
