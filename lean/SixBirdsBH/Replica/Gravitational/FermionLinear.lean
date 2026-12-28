import SixBirdsBH.Replica.Gravitational.FermionExact
import SixBirdsBH.Replica.Gravitational.FermionHalf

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

def applyField (L : Fin m → Mat n) (c : α → Fin m → ℝ) (i : α) : Mat n :=
  ∑ j, c i j • L j

theorem distribute (L : Fin m → Mat n) (c : α → Fin m → ℝ) (w : List α) :
    tr (word (applyField L c) w) =
      ∑ y : Fin w.length → Fin m, tr (word L (List.ofFn y)) *
        (∏ j, c (w.get j) (y j) : ℝ) := by
  have he : word (applyField L c) w =
      orderedFactors (fun j => ∑ i, c (w.get j) i • L i) := by
    change word _ _ = orderedFactors (fun j => applyField L c (w.get j))
    simp [word,orderedFactors,←List.map_ofFn]
  rw [tr,he,ordered_matrix_trace_expand_position
    (fun (_ : Fin w.length) i => L i) (fun j i => c (w.get j) i),Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : orderedFactors (fun j => L (y j)) = word L (List.ofFn y) := by
    simp [word,orderedFactors,List.map_ofFn,Function.comp_def]
  rw [hy,tr,div_mul_eq_mul_div]

variable {f : Fin m → ℕ}
theorem linear (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
    (h : m ≤ d) (hf : Fits m d f) (c : α → Fin m → ℝ) :
    parity (applyField (site e s h f) c) ∧
    law (applyField (site e s h f) c) = law (applyField (synchronizedSpinMatrix s) c) := by
  constructor
  · intro w hw
    rw [law,real_trace,distribute,Finset.sum_eq_zero]
    · simp
    intro y _
    rw [(exact_spin e s h hf (List.ofFn y)).2 (by simpa using hw),zero_mul]
  funext w
  rw [law,law,real_trace,real_trace,distribute,distribute]
  exact congrArg Complex.re (Finset.sum_congr rfl fun y _ =>
    congrArg (· * _) (exact_spin e s h hf (List.ofFn y)).1)

#print axioms distribute
#print axioms linear
end SixBirdsBH.Replica.Gravitational.Fermion
