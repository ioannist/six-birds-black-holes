import SixBirdsBH.Replica.Gravitational.PinchExchange
import SixBirdsBH.Replica.Gravitational.PinchColours

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable {p u v f g y : ℝ[X]}

variable (hq : q ∈ Set.Icc (0:ℝ) 1)

def link (q : ℝ) (u v : ℝ[X]) (x y : Alg) :=
  state q (x * onA u * y * onA v)

def both (i j : Fin 3) (f : ℝ[X]) := Sym i * onA f * Sym j
abbrev bb := both B B
abbrev cc := both Cc Cc
abbrev bc := both B Cc
abbrev cb := both Cc B
def error (p y : ℝ[X]) := bb p - onA y

include hq in
theorem turn (u v : ℝ[X]) (x z : Alg) :
    link q u v x z = link q v u z x := by
  rw [link,mul_assoc _ z _,cyclic hq,link,mul_assoc _ x _]

theorem allowed (u : ℝ[X]) : onA u ∈ plain B := scalar (by decide : A ≠ B) _
theorem allowed' (u : ℝ[X]) : onA u ∈ plain Cc := scalar (by decide : A ≠ Cc) _

theorem left {x : Alg} (hp : Project q p y) (hx : x ∈ plain B) (u v : ℝ[X]) :
    link q u v (bb p) x = link q u v (onA y) x := by
  have he := hp _ (mul_mem (mul_mem (allowed u) hx) (allowed v))
  simpa only [link,bb,both,mul_assoc] using he

theorem other_left {x : Alg} (hp : Project q p y) (hx : x ∈ plain Cc) (u v : ℝ[X]) :
    link q u v (cc p) x = link q u v (onA y) x := by
  have he := partner hp _ (mul_mem (mul_mem (allowed' u) hx) (allowed' v))
  simpa only [link,cc,both,mul_assoc] using he

include hq in
theorem center (hp : Project q p y) (u v : ℝ[X]) :
    link q u v (error p y) (error p y) =
      link q u v (bc p) (cb p) + link q u v (bc p) (bc p) := by
  have hd : link q u v (bb p) (cc p) = link q u v (onA y) (onA y) := by
    have hc : cc p ∈ plain B := mul_mem (mul_mem
      (present (by decide : Cc ≠ B)) (allowed p)) (present (by decide : Cc ≠ B))
    rw [left hp hc,turn hq,other_left hp (allowed' _),turn hq]
  have hw : link q u v (bb p) (bb p) =
      link q u v (bb p) (cc p) + link q u v (bc p) (cb p) + link q u v (bc p) (bc p) := by
    simpa only [link,bb,cc,bc,cb,both,mul_assoc,four] using four_rule q p u p v
  have hr : link q u v (onA y) (bb p) = link q u v (onA y) (onA y) := by
    rw [turn hq,left hp (allowed _),turn hq]
  have ha := left hp (allowed y) u v
  rw [hd] at hw
  simp only [link,error,mul_sub,sub_mul,map_sub] at hr ha hw ⊢
  linarith

#print axioms turn
#print axioms left
#print axioms other_left
#print axioms center
end SixBirdsBH.Replica.Gravitational.Pinch
