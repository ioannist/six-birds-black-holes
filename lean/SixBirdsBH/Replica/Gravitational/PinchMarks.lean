import SixBirdsBH.Replica.Gravitational.PinchSplit
import SixBirdsBH.Replica.Gravitational.PinchSandwich

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable (q : ℝ)

theorem footprint {b d : ℕ} (f : Fin b → Fin d) (w : List (Fin b)) (Q : Fin d → Fin d → ℝ) :
    tr Q (letters (w.map f)) = synchronizedMixedMoment Q (f ∘ w.get) := by
  rw [read,synchronized_mixed_moment_opening_sum,
    replica_opening_sum_eq_scan _ _ _ (replica_finRange_pairwise_lt _),
    replica_scan_moment_eq_colour_rec Q _ [] _ (by simp) (replica_finRange_pairwise_lt _) (by simp)]
  simp only [List.map_nil,← List.map_map,List.map_get_finRange]

def marked (i j k l : ℕ) : List (Fin 5) :=
  [1] ++ List.replicate i 0 ++ [2] ++ List.replicate j 0 ++ [3] ++
    List.replicate k 0 ++ [4] ++ List.replicate l 0

theorem marked_four (i j k l : ℕ) : Four (marked i j k l).get := by
  apply four_list
  intro u
  have h (n : ℕ) : (List.replicate n (0 : Fin 5)).count u.succ = 0 :=
    List.count_eq_zero_of_not_mem (by simp)
  simp only [marked,List.count_append,h]
  fin_cases u <;> decide

abbrev onA := eval A
abbrev four (f : Painting) (x y z u : ℝ[X]) :=
  state q (Sym (f 0) * onA x * Sym (f 1) * onA y *
    Sym (f 2) * onA z * Sym (f 3) * onA u)

theorem mark_eval (i j k l : ℕ) (f : Painting) :
    four q f (X^i) (X^j) (X^k) (X^l) =
    synchronizedMixedMoment (dye q) (paint f ∘ (marked i j k l).get) := by
  rw [← footprint]
  simp [four,marked,onA,eval,paint,letters,synchronizedPolynomialWord,Sym,mul_assoc,A]
  rfl

#print axioms footprint
#print axioms marked_four
#print axioms mark_eval
end SixBirdsBH.Replica.Gravitational.Pinch
