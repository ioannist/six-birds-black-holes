import SixBirdsBH.Replica.Gravitational.PinchObserve

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable {p u v f g y : ℝ[X]}

variable (hq : q ∈ Set.Icc (0:ℝ) 1)

def majorant (q : ℝ) (p : ℝ[X]) : Tests :=
  fun u v => 2 * link q u v (bc p) (cb p)

include hq in
theorem dominated (hp : Project q p y) (r : ℝ) (m : ℕ) :
    state q (star (power r (error p y) m) * power r (error p y) m) ≤
      (step r)^[m+m] (majorant q p) 1 1 := by
  let G := fun u v => 2 * form q (error p y) u v + 1 * form q (skew p) u v
  have he : G = fun u v => 2 * majorant q p u v + 0 * majorant q p u v := by
    funext u v; simp only [G,one_mul,zero_mul,add_zero,majorant]
    rw [double hq hp];ring
  have hh := congrArg (fun t : Tests => (step r)^[m+m] t 1 1) he
  simp only [G,combo] at hh
  simp only [one_mul,zero_mul,add_zero,← squared hq] at hh
  linarith [positive hq (power r (skew p) m)]

include hq in
theorem bound (p : ℝ[X]) (hu : Project q u f) (hv : Project q v g) :
    majorant q p u v = 2 * state q (onA (g*p*f*p)) := by
  rw [majorant,evaluate hq hu hv]

theorem single_field (hu : Project q u f) (v : ℝ[X]) :
    form q (Sym B) u v = state q (onA (f*v)) := by
  rw [form,link,FreeAlgebra.star_ι,map_mul (onA)]
  exact hu _ (allowed v)

#print axioms dominated
#print axioms bound
#print axioms single_field
end SixBirdsBH.Replica.Gravitational.Pinch
