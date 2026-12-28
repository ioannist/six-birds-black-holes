import SixBirdsBH.Replica.Gravitational.WallArcCoupling

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {F : ℝ → ℝ → ℝ}

def square (b K : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∀ x, |x| ≤ b → ∀ y, |y| ≤ b →
    Lip b (K*|x-y|) (fun u => F x u - F y u)

theorem sample_sub (X : Fin D → ℝ) (f g : ℝ → ℝ) :
    sample X (fun x => f x - g x) = sample X f - sample X g := by
  simp only [sample,Finset.sum_sub_distrib,mul_sub]

theorem delta_sub (X : Fin D → ℝ) (hf : Continuous f) (hg : Continuous g) :
    delta hl X (fun x => f x - g x) = delta hl X f - delta hl X g := by
  rw [delta,sample_sub,integral_sub ((on_q hl).int hf) ((on_q hl).int hg),delta,delta]
  ring

theorem delta_cont (X : Fin D → ℝ) (hc : Continuous (Function.uncurry F)) :
    Continuous (fun x => delta hl X (F x)) := by
  exact (continuous_const.mul
    (continuous_finset_sum _ (fun i _ => right hc (X i)))).sub ((on_q hl).cont hc)

def second (X : Fin D → ℝ) (F : ℝ → ℝ → ℝ) :=
  delta hl X (fun x => delta hl X (F x))

include hd in
theorem double_price (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b)
    (hc : Continuous (Function.uncurry F)) (hk : 0 ≤ K) (hp : square b K F) :
    |second hl X F| ≤ K * cost hl X ^ 2 := by
  have hn : 0 ≤ cost hl X := positive_cost hl
  rw [sq,←mul_assoc]
  refine transport hl hd hab hX (delta_cont hl X hc) (mul_nonneg hk hn) ?_
  intro x hx y hy
  rw [←delta_sub hl X (left hc x) (left hc y),mul_right_comm K (cost hl X)]
  exact transport hl hd hab hX ((left hc x).sub (left hc y)) (by positivity) (hp x hx y hy)

#print axioms square
#print axioms sample_sub
#print axioms delta_sub
#print axioms delta_cont
#print axioms second
#print axioms double_price
end SixBirdsBH.Replica.Gravitational.WallInverse
