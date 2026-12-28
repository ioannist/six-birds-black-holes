import SixBirdsBH.Replica.Gravitational.FermionMidpoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

variable {α : Type*} {L R : α → Mat n} {w : List α}
variable {P Q A B : Mat n}

variable {D : Fin 2 → ℕ} {u v : List (Fin 2) → ℝ}

abbrev Tests := List (Fin 2) → ℝ

def Room (m : ℕ) (D : Fin 2 → ℕ) (S : Finset (MajoranaLabel n)) : Prop :=
  (∀ i, Even (D i) ∧ m ≤ D i) ∧ m*(D 0 + D 1 + 1) ≤ S.card

def Realizes (D : Fin 2 → ℕ) (S : Finset (MajoranaLabel n)) (u : Tests) :=
  ∃ L : Fin 2 → Mat n, (∀ i, L i ∈ grade S (D i)) ∧ parity L ∧ law L = u

/-- Eventual realization for any large enough even degrees and label supply. -/
def bank : Set Tests :=
  {u | ∃ m : ℕ, ∀ {n : ℕ} (D : Fin 2 → ℕ) (S : Finset (MajoranaLabel n)),
    Room m D S → Realizes D S u}

theorem smaller (h : Room m D S) (hle : k ≤ m) : Room k D S :=
  ⟨fun i => ⟨(h.1 i).1,hle.trans (h.1 i).2⟩,
    (Nat.mul_le_mul_right _ hle).trans h.2⟩

theorem strips (h : Room (m+4) D S) :
    ∃ U V W, U ⊆ S ∧ V ⊆ S ∧ W ⊆ S ∧ U.card = 2 ∧ V.card = 2 ∧
      Disjoint U V ∧ Disjoint U W ∧ Disjoint V W ∧
      Room m (fun i => D i - 2) W := by
  have hh := h.2
  rw [add_mul] at hh
  obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq (s:=S) (n:=2) (by omega)
  have he := Finset.card_sdiff_of_subset hu
  obtain ⟨V,hv,hk⟩ := Finset.exists_subset_card_eq (s:=S\U) (n:=2) (by omega)
  have hw := Finset.card_sdiff_of_subset hv
  have hsu : Disjoint U (S\U) := (Finset.disjoint_left.mpr fun _ h hh => (Finset.mem_sdiff.mp hh).2 h)
  refine ⟨U,V,(S \ U) \ V,hu,hv.trans Finset.sdiff_subset,
    Finset.sdiff_subset.trans Finset.sdiff_subset,hc,hk,
    hsu.mono_right hv,hsu.mono_right Finset.sdiff_subset,(Finset.disjoint_left.mpr fun _ h hh => (Finset.mem_sdiff.mp hh).2 h),
    fun i => ?_,?_⟩
  · dsimp only
    obtain ⟨⟨j,hj⟩,hl⟩ := h.1 i
    exact ⟨⟨j-1,by omega⟩,by omega⟩
  · refine (Nat.mul_le_mul_left m (show D 0 - 2 + (D 1 - 2) + 1 ≤ D 0 + D 1 + 1 by omega)).trans ?_
    omega

#print axioms smaller
#print axioms strips
end SixBirdsBH.Replica.Gravitational.Fermion
