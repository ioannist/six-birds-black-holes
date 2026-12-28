import SixBirdsBH.Replica.Gravitational.PinchRecolour

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable {p u v f g y : ℝ[X]}

def flip := Equiv.swap B Cc
def exchange := recolour flip

theorem swap (q : ℝ) (x : Alg) : state q (exchange x) = state q x := by
  apply colour_law flip flip.injective
  intro i j
  have he (k) : deg (flip k) = deg k := by fin_cases k <;> decide
  rw [dye,dye,he,he]

theorem exchange_A (p : ℝ[X]) : exchange (onA p) = onA p := by
  induction p using poly with
  | power i =>
    rw [map_pow,Polynomial.aeval_X,map_pow]
    have he : exchange (Sym A) = Sym A := (recolour_sym flip A).trans (by rfl)
    rw [he]
  | plus x y hx hy => rw [map_add,map_add,hx,hy]
  | scale r x hx => rw [map_smul,map_smul,hx]

theorem exchange_B : exchange (Sym B) = Sym Cc := (recolour_sym flip B).trans (by rfl)
theorem exchange_C : exchange (Sym Cc) = Sym B := (recolour_sym flip Cc).trans (by rfl)

theorem exchange_plain {x : Alg} (hx : x ∈ plain Cc) : exchange x ∈ plain B := by
  refine outside (P := fun z => exchange z ∈ plain B) hx ?_ (by simp) ?_ ?_
  · intro w hw
    clear hx
    induction w with
    | nil => change exchange 1 ∈ _;simp
    | cons i w ih =>
      have hi : i ≠ Cc := by intro hh;exact hw (by simp [hh])
      have hu : flip i ≠ B := by
        intro he
        exact hi (flip.injective (he.trans (show B = flip Cc from rfl)))
      change exchange (Sym i * letters w) ∈ _
      rw [map_mul]
      apply mul_mem _ (ih (fun h => hw (List.mem_cons_of_mem _ h)))
      exact (recolour_sym flip i).symm ▸ present hu
  · intro f g hf hg
    rw [map_add]; exact add_mem hf hg
  · intro r f hf
    rw [map_smul]; exact Subalgebra.smul_mem _ hf _

abbrev Project (q : ℝ) (p y : ℝ[X]) := Pair (dye q) A B p y

theorem partner (hp : Project q p y) : Pair (dye q) A Cc p y := by
  intro x hx
  change state q (Sym Cc * onA p * Sym Cc * x) = state q (onA y * x)
  rw [←swap q (Sym Cc * _ * _ * _),←swap q (onA y * _)]
  simp only [map_mul,exchange_A,exchange_C]
  exact hp _ (exchange_plain hx)

#print axioms swap
#print axioms exchange_A
#print axioms exchange_plain
#print axioms partner
end SixBirdsBH.Replica.Gravitational.Pinch
