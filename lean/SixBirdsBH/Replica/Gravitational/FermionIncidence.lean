import SixBirdsBH.Replica.Gravitational.FermionGrid

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

variable {s : Fin m → Fin m → Bool} {i j : Fin m}
variable {e : Fin m × Fin d ↪ MajoranaLabel n}
variable {h : m ≤ d} {u v : Fin d}

variable {f : Fin m → ℕ}

def row (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
    (h : m ≤ d) (f : Fin m → ℕ) (i : Fin m) :=
  (Finset.univ.filter (fun u : Fin d => u.val < f i)).image (fun u => e (key s h i u))

theorem in_row : a ∈ row e s h f i ↔ ∃ u : Fin d, u.val < f i ∧ e (key s h i u) = a := by
  simp [row]

theorem row_size (hf : f i ≤ d) : (row e s h f i).card = f i := by
  unfold row
  rw [Finset.card_image_of_injective _ (fun u v he => same_key (e.injective he))]
  let E : Fin (f i) ↪ Fin d := Fin.castLEEmb hf
  have he : Finset.univ.filter (fun u : Fin d => u.val < f i) = Finset.univ.map E := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · exact fun hx => ⟨⟨x.val,hx⟩,rfl⟩
    rintro ⟨x,rfl⟩;exact x.isLt
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem private_slot (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
    (h : m ≤ d) (hf : ∀ i, m ≤ f i) (i : Fin m) :
    ∃ a ∈ row e s h f i, ∀ j, j ≠ i → a ∉ row e s h f j := by
  refine ⟨e (key s h i (i.castLE h)),in_row.mpr ⟨_,i.isLt.trans_le (hf i),rfl⟩,?_⟩
  intro j hj ha
  obtain ⟨v,_,he⟩ := in_row.mp ha
  rcases hj.lt_or_gt with h'|h'
  · have hh := (overlap h' (e.injective he)).2.1
    exact h'.ne' (Fin.ext (congrArg (fun x : Fin d => x.val) hh))
  have hh := (overlap h' (e.injective he.symm)).1
  exact h'.ne (Fin.ext (congrArg (fun x : Fin d => x.val) hh))

#print axioms row_size
#print axioms private_slot
end SixBirdsBH.Replica.Gravitational.Fermion
