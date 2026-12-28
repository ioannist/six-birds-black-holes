import SixBirdsBH.Replica.Gravitational.PinchFilter

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable {p u v f g y : ℝ[X]}

variable (hq : q ∈ Set.Icc (0:ℝ) 1)

abbrev Tests := ℝ[X] → ℝ[X] → ℝ
def delta (t : Tests) : Tests := fun u v => t (u * X) v - t u (X * v)
def step (r : ℝ) (t : Tests) : Tests := fun u v => t u v - r * delta (delta t) u v

theorem gradient (q : ℝ) (x z : Alg) :
    (fun u v => link q u v x (gap z)) = delta (fun u v => link q u v x z) := by
  ext u v
  simp only [link,delta,gap,map_mul,Polynomial.aeval_X,mul_sub,sub_mul,map_sub,mul_assoc]

theorem movement (q r : ℝ) (x z : Alg) :
    (fun u v => link q u v x (reduce r z)) = step r (fun u v => link q u v x z) := by
  have he := gradient q x z
  have hh := gradient q x (gap z)
  rw [he] at hh
  funext u v
  rw [step,← hh]
  simp only [link,reduce,mul_sub,sub_mul,map_sub,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]

theorem repeat_step (q r : ℝ) (x : Alg) (m : ℕ) :
    (fun u v => link q u v (star x) (power r x m)) = (step r)^[m] (form q x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [power,Function.iterate_succ_apply',movement]
    rw [← ih];rfl

include hq in
theorem squared (r : ℝ) (x : Alg) (m : ℕ) :
    state q (star (power r x m) * power r x m) =
      (step r)^[m+m] (form q x) 1 1 := by
  rw [square hq,←repeat_step]
  simp [link,couple]

theorem combo (r a b : ℝ) (x y : Tests) (m : ℕ) :
    (step r)^[m] (fun u v => a*x u v + b*y u v) =
      fun u v => a*((step r)^[m] x u v) + b*((step r)^[m] y u v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext u v; simp only [step,delta];ring

#print axioms gradient
#print axioms movement
#print axioms repeat_step
#print axioms squared
#print axioms combo
end SixBirdsBH.Replica.Gravitational.Pinch
