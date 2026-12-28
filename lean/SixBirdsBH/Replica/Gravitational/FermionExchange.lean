import SixBirdsBH.Replica.Gravitational.FermionIncidence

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

def site (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
    (h : m ≤ d) (f : Fin m → ℕ) (i : Fin m) :=
  atom (row e s h f i)

def Fits (m d : ℕ) (f : Fin m → ℕ) := ∀ i, m ≤ f i ∧ f i ≤ d ∧ Even (f i)

theorem row_even (hf : Fits m d f) (i : Fin m) : Even (row e s h f i).card := by
  rw [row_size (hf i).2.1]
  exact (hf i).2.2

theorem pair_sign (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
    (h : m ≤ d) (hf : Fits m d f) (hij : i < j) :
    site e s h f i * site e s h f j =
      (if s i j then (-1:ℂ) else 1) • (site e s h f j * site e s h f i) := by
  unfold site
  split
  · rename_i hs
    rw [neg_one_smul]
    let a := e (key s h i (j.castLE h))
    have ha : a ∈ row e s h f i := in_row.mpr ⟨_,j.isLt.trans_le (hf i).1,rfl⟩
    have hb : a ∈ row e s h f j :=
      in_row.mpr ⟨i.castLE h,i.isLt.trans_le (hf j).1,congrArg e (share h hij hs).symm⟩
    refine single (row_even hf j) ha hb ?_
    intro b hb hc
    obtain ⟨u,_,rfl⟩ := in_row.mp hb
    obtain ⟨v,_,he⟩ := in_row.mp hc
    rw [(overlap hij (e.injective he.symm)).1]
  · rename_i hs
    rw [one_smul]
    apply (separate (row_even hf j) _).eq
    rw [Finset.disjoint_left]
    intro b hb hc
    obtain ⟨u,_,rfl⟩ := in_row.mp hb
    obtain ⟨v,_,he⟩ := in_row.mp hc
    exact hs (overlap hij (e.injective he.symm)).2.2

theorem exchange (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
    (h : m ≤ d) (hf : Fits m d f) (i j : Fin m) :
    site e s h f i * site e s h f j =
      synchronizedSpinSign s i j • (site e s h f j * site e s h f i) := by
  rcases lt_trichotomy i j with hij|rfl|hij
  · simpa only [synchronizedSpinSign,if_neg hij.ne,if_pos hij] using pair_sign e s h hf hij
  · simp [synchronizedSpinSign]
  rw [synchronizedSpinSign,if_neg hij.ne',if_neg (not_lt_of_ge hij.le),pair_sign e s h hf hij]
  split <;> simp

#print axioms pair_sign
#print axioms exchange
end SixBirdsBH.Replica.Gravitational.Fermion
