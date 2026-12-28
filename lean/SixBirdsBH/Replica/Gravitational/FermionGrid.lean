import SixBirdsBH.Replica.Gravitational.FermionSign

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

def key (s : Fin m → Fin m → Bool) (h : m ≤ d) (i : Fin m) (u : Fin d) : Fin m × Fin d :=
  if hu : u.val < i.val then
    let j := (⟨u.val,hu.trans i.isLt⟩ : Fin m)
    if s j i then (j,i.castLE h) else (i,u)
  else (i,u)

theorem key_cases (s : Fin m → Fin m → Bool) (h : m ≤ d) (i : Fin m) (u : Fin d) :
    key s h i u = (i,u) ∨ ∃ j : Fin m,
      u = j.castLE h ∧ j < i ∧ s j i = true ∧ key s h i u = (j,i.castLE h) := by
  unfold key
  split
  · rename_i hu
    dsimp only
    split
    · exact .inr ⟨⟨_,hu.trans i.isLt⟩,rfl,hu,by assumption,rfl⟩
    exact .inl rfl
  exact .inl rfl

theorem same_key (hij : key s h i u = key s h i v) : u=v := by
  rcases key_cases s h i u with hr|⟨a,rfl,ha,_,hr⟩ <;>
    rcases key_cases s h i v with ht|⟨b,rfl,hb,_,ht⟩ <;>
      rw [hr,ht,Prod.mk.injEq] at hij
  · exact hij.2
  · exact (hb.ne hij.1.symm).elim
  · exact (ha.ne hij.1).elim
  · rw [hij.1]

theorem overlap (hij : i<j) (hz : key s h i u = key s h j v) :
    u = j.castLE h ∧ v = i.castLE h ∧ s i j = true := by
  rcases key_cases s h i u with hr|⟨a,rfl,ha,_,hr⟩ <;>
    rcases key_cases s h j v with ht|⟨b,rfl,hb,hs,ht⟩ <;>
      rw [hr,ht,Prod.mk.injEq] at hz
  · exact (hij.ne hz.1).elim
  · obtain ⟨rfl,rfl⟩ := hz
    exact ⟨rfl,rfl,hs⟩
  · exact ((ha.trans hij).ne hz.1).elim
  · exact (hij.ne (Fin.ext (congrArg (fun x : Fin d => x.val) hz.2))).elim

theorem share (h : m ≤ d) (hij : i < j) (hs : s i j = true) :
    key s h i (j.castLE h) = key s h j (i.castLE h) := by
  have he : i.val < j.val := hij
  simp [key,he,not_lt.mpr he.le,hs]

#print axioms same_key
#print axioms overlap
#print axioms share
end SixBirdsBH.Replica.Gravitational.Fermion
