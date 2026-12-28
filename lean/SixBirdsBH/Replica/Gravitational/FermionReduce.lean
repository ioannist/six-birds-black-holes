import SixBirdsBH.Replica.Gravitational.FermionExchange
import SixBirdsBH.Replica.Gravitational.FermionTrace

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

variable (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
  (h : m ≤ d) (hf : Fits m d f)

include hf in
theorem commute_to_end (i : Fin m) (w : List (Fin m)) :
    site e s h f i * word (site e s h f) w =
      (w.map (synchronizedSpinSign s i)).prod •
        (word (site e s h f) w * site e s h f i) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [word_cons,List.map_cons,List.prod_cons,←mul_assoc,exchange e s h hf,
      smul_mul_assoc,mul_assoc,ih,mul_smul_comm,smul_smul,mul_assoc]

include hf in
theorem reduce (i : Fin m) (w v : List (Fin m)) :
    word (site e s h f) (i::(w++i::v)) =
      (w.map (synchronizedSpinSign s i)).prod • word (site e s h f) (w++v) := by
  have he (w v : List (Fin m)) :
      word (site e s h f) (w++v) = word (site e s h f) w * word (site e s h f) v :=
    by simp [word]
  have hs : site e s h f i * site e s h f i = 1 := square (row_even hf i)
  rw [word_cons,he,word_cons,←mul_assoc,commute_to_end e s h hf,smul_mul_assoc,mul_assoc,
    ← mul_assoc (site e s h f i),hs,one_mul,he]

include hf in
theorem isolated {w : List (Fin m)} (hi : i ∉ w) :
    (word (site e s h f) (i::w)).trace = 0 := by
  obtain ⟨a,ha,hu⟩ := private_slot e s h (fun j => (hf j).1) i
  have hc : Commute (majoranaMatrix a) (word (site e s h f) w) := by
    induction w with
    | nil => simp
    | cons j w ih =>
      have h' : i ≠ j ∧ i ∉ w := by simpa using hi
      exact (fixed (row_even hf j) (hu j (Ne.symm h'.1))).mul_right (ih h'.2)
  exact zero_marker a (flip (row_even hf i) ha) hc

#print axioms reduce
#print axioms isolated
end SixBirdsBH.Replica.Gravitational.Fermion
