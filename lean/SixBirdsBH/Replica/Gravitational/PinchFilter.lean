import SixBirdsBH.Replica.Gravitational.PinchNested

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable {p u v f g y : ℝ[X]}

variable (hq : q ∈ Set.Icc (0:ℝ) 1)

def gap (x : Alg) := Sym A * x - x * Sym A
def reduce (r : ℝ) (x : Alg) := x - r • gap (gap x)
def power (r : ℝ) (x : Alg) (m : ℕ) := (reduce r)^[m] x

def couple (q : ℝ) (x z : Alg) := state q (star x * z)

include hq in
theorem move_gap (x z : Alg) : couple q (gap x) z = couple q x (gap z) := by
  have hh := cyclic hq (Sym A) (star x * z)
  simp only [couple,gap,star_sub,StarMul.star_mul,FreeAlgebra.star_ι,sub_mul,mul_sub,
    map_sub,mul_assoc]
  rw [hh,mul_assoc (star x) z]

theorem reduce_right (q r : ℝ) (x z : Alg) :
    couple q x (reduce r z) = couple q x z - r * couple q x (gap (gap z)) := by
  simp only [couple,reduce,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul]

include hq in
theorem move (r : ℝ) (x z : Alg) :
    couple q (reduce r x) z = couple q x (reduce r z) := by
  rw [reduce_right,reduce]
  simp only [couple,star_sub,star_real,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul]
  rw [← couple,← couple,← couple,move_gap hq,move_gap hq]

include hq in
theorem move_all (r : ℝ) (x z : Alg) (m : ℕ) :
    couple q (power r x m) z = couple q x (power r z m) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [power,Function.iterate_succ_apply',move hq]
    exact ih _

include hq in
theorem square (r : ℝ) (x : Alg) (m : ℕ) :
    state q (star (power r x m) * power r x m) = couple q x (power r x (m + m)) := by
  change couple _ _ _ = _
  rw [move_all hq,power,power,power,Function.iterate_add_apply]

#print axioms move_gap
#print axioms move
#print axioms move_all
#print axioms square
end SixBirdsBH.Replica.Gravitational.Pinch
