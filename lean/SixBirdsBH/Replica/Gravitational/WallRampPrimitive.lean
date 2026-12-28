import SixBirdsBH.Replica.Gravitational.WallRampLimit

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

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

variable {H : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    (hg : Continuous (Function.uncurry G)) (hh : Continuous (Function.uncurry H))
    (hd₁ : ∀ x y, HasDerivAt (fun z => F z y) (G x y) x)
    (hd₂ : ∀ x y, HasDerivAt (fun z => G z y) (H x y) x)

def jointWalk (x y t : ℝ) := x+(y-x)*t

theorem integral_walk (hf : Continuous f) (x y : ℝ) :
    (∫ t in x..y, f t) = (y-x)*(∫ t, f (jointWalk x y t) ∂seg) := by
  by_cases h : y = x
  · subst y;simp
  have hn := sub_ne_zero.mpr h
  rw [seg,←intervalIntegral.integral_of_le zero_le_one]
  unfold jointWalk
  rw [intervalIntegral.integral_comp_add_mul _ hn,mul_zero,add_zero,mul_one,
    show x + (y-x) = y by ring]
  simp [smul_eq_mul,←mul_assoc,hn]

def tail (a : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) := ∫ y in x..a, F x y

include hc

theorem walk_cont (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => ∫ t, F x (jointWalk (u x) (v x) t) ∂seg) := by
  exact on_seg.cont (F := fun x t => F x (jointWalk (u x) (v x) t))
    (hc.comp (show Continuous (fun z : ℝ × ℝ =>
      (z.1,jointWalk (u z.1) (v z.1) z.2)) by unfold jointWalk;fun_prop))

theorem tail_cont (a : ℝ) : Continuous (tail a F) := by
  unfold tail
  simp_rw [fun x => integral_walk (left hc x) x a]
  exact (continuous_const.sub continuous_id).mul
    (walk_cont hc id (fun _ => a) continuous_id continuous_const)

#print axioms jointWalk
#print axioms integral_walk
#print axioms tail
#print axioms walk_cont
#print axioms tail_cont
end SixBirdsBH.Replica.Gravitational.WallInverse
