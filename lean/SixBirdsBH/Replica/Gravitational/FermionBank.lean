import SixBirdsBH.Replica.Gravitational.FermionLinear
import SixBirdsBH.Replica.Gravitational.FermionBlend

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

variable (b : Fin m → Fin 2) (s : Fin m → Fin m → Bool) (g : Fin m → ℝ)

def choose (b : Fin m → Fin 2) (g : Fin m → ℝ) (i : Fin 2) (x : Fin m) :=
  if b x = i then g x else 0

/-- Each physical site has its exact prescribed degree according to its colour. -/
theorem finite_spin : law (applyField (synchronizedSpinMatrix s) (choose b g)) ∈ bank := by
  refine ⟨m,?_⟩
  intro n D S hr
  let d := D 0 + D 1 + 1
  let f (i) := D (b i)
  have he (x : Fin 2) : D x ≤ d := by
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> unfold d <;> omega
  have hh : m ≤ d := (hr.1 0).2.trans (he 0)
  have hf : Fits m d f := fun i => ⟨(hr.1 _).2,he _,(hr.1 _).1⟩
  obtain ⟨E⟩ : Nonempty (Fin m × Fin d ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr.2)
  let e := E.trans (Function.Embedding.subtype (· ∈ S))
  obtain ⟨ho,hl⟩ := linear e s hh hf (choose b g)
  refine ⟨_,fun i => ?_,ho,hl⟩
  apply Submodule.sum_mem
  intro j _
  unfold choose
  split
  · rename_i h
    apply Submodule.smul_mem
    refine generator ?_ ((row_size (hf j).2.1).trans (congrArg D h))
    intro a ha
    obtain ⟨u,_,rfl⟩ := in_row.mp ha
    exact (E _).property
  simp

theorem sample (s : Fin (2*m) × Fin (2*m) → Bool) (g : Fin (2*m) → ℝ) :
    law (synchronizedSpinField (c:=2) (n:=m) s g) ∈ bank := by
  let b := fun i : Fin (2*m) => (finProdFinEquiv.symm i : Fin 2 × Fin m).1
  have he : synchronizedSpinField (c:=2) (n:=m) s g =
      applyField (synchronizedSpinMatrix (fun i j => s (i,j))) (choose b g) := by
    funext a
    refine Finset.sum_congr rfl fun i _ => ?_
    change g i • (if b i = a then synchronizedSpinMatrix _ i else 0) = _
    rw [choose]
    split <;> simp
  rw [he]
  exact finite_spin _ _ _

#print axioms finite_spin
#print axioms sample
end SixBirdsBH.Replica.Gravitational.Fermion
