import SixBirdsBH.Replica.Gravitational.PinchCenter

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable {p u v f g y : ℝ[X]}

variable (hq : q ∈ Set.Icc (0:ℝ) 1)

def skew (p : ℝ[X]) := bc p - cb p
def form (q : ℝ) (x : Alg) (u v : ℝ[X]) := link q u v (star x) x

theorem star_real (r : ℝ) (x : Alg) : star (r • x) = r • star x := by
  rw [Algebra.smul_def,StarMul.star_mul,FreeAlgebra.star_algebraMap,
    Algebra.smul_def,Algebra.commutes r (star x)]

theorem onA_star (f : ℝ[X]) : star (onA f) = onA f := by
  induction f using poly with
  | power i => rw [map_pow,Polynomial.aeval_X,star_pow,FreeAlgebra.star_ι]
  | plus f g hf hg => rw [map_add,star_add,hf,hg]
  | scale r f hf => rw [map_smul,star_real,hf]

theorem both_star (i j : Fin 3) (f : ℝ[X]) : star (both i j f) = both j i f := by
  rw [both,StarMul.star_mul,StarMul.star_mul,onA_star,FreeAlgebra.star_ι,
    FreeAlgebra.star_ι,both,mul_assoc]

theorem swap_link (q : ℝ) (u v : ℝ[X]) (x y : Alg) :
    link q u v x y = link q u v (exchange x) (exchange y) := by
  rw [link,← swap q,link]
  simp only [map_mul,exchange_A]

theorem change_bc (p : ℝ[X]) : exchange (bc p) = cb p := by
  simp only [bc,cb,both,map_mul,exchange_B,exchange_A,exchange_C]

theorem change_cb (p : ℝ[X]) : exchange (cb p) = bc p := by
  simp only [bc,cb,both,map_mul,exchange_B,exchange_A,exchange_C]

include hq in
theorem double (hp : Project q p y) (u v : ℝ[X]) :
    2 * form q (error p y) u v + form q (skew p) u v =
      4 * link q u v (bc p) (cb p) := by
  have he : star (error p y) = error p y := by rw [error,star_sub,onA_star,bb,both_star]
  have hs : star (skew p) = cb p - bc p := by rw [skew,star_sub,bc,cb,both_star,both_star]
  have hc : link q u v (cb p) (bc p) = link q u v (bc p) (cb p) := by
    rw [swap_link,change_cb,change_bc]
  have hd : link q u v (cb p) (cb p) = link q u v (bc p) (bc p) := by
    rw [swap_link,change_cb]
  rw [form,he,center hq hp,form,hs,skew]
  simp only [link,sub_mul,mul_sub,map_sub] at hc hd ⊢
  linarith

#print axioms onA_star
#print axioms both_star
#print axioms double
end SixBirdsBH.Replica.Gravitational.Pinch
