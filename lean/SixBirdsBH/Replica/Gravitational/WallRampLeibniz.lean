import SixBirdsBH.Replica.Gravitational.WallRampPrimitive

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

include hc

theorem moving_edge (x : ℝ) :
    HasDerivAt (fun z => ∫ y in x..z, F z y) (F x x) x := by
  let J (z : ℝ) := ∫ t, F z (jointWalk x z t) ∂seg
  have hj : Continuous J := walk_cont hc (fun _ => x) id continuous_const continuous_id
  have he : J x = F x x := by simp [J,jointWalk]
  rw [hasDerivAt_iff_tendsto_slope,←he]
  refine (hj.continuousWithinAt (x := x) (s := {x}ᶜ)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z - x ≠ 0 := sub_ne_zero.mpr hz
  rw [slope_def_field,integral_walk (left hc z),intervalIntegral.integral_same,
    sub_zero,mul_div_cancel_left₀ _ hn]

include hg hd₁

theorem fixed_edge (x a : ℝ) :
    HasDerivAt (fun z => ∫ y in x..a, F z y) (∫ y in x..a, G x y) x := by
  have hv : Continuous (fun z : ℝ × ℝ => (z.1,jointWalk x a z.2)) := by unfold jointWalk;fun_prop
  have hd := on_seg.diff (F := fun u t => F u (jointWalk x a t))
    (G := fun u t => G u (jointWalk x a t)) (hc.comp hv) (hg.comp hv)
    (fun u t => hd₁ u (jointWalk x a t)) x
  simp_rw [fun z => integral_walk (left hc z) x a]
  rw [integral_walk (left hg x)]
  exact hd.const_mul _

theorem tail_diff (a x : ℝ) :
    HasDerivAt (tail a F) (tail a G x - F x x) x := by
  have he (z : ℝ) : tail a F z = (∫ y in x..a, F z y) - ∫ y in x..z, F z y := by
    rw [intervalIntegral.integral_interval_sub_left
      ((left hc z).intervalIntegrable _ _) ((left hc z).intervalIntegrable _ _)]
    rfl
  rw [show tail a F = _ from funext he]
  exact (fixed_edge hc hg hd₁ x a).sub (moving_edge hc x)

#print axioms moving_edge
#print axioms fixed_edge
#print axioms tail_diff
end SixBirdsBH.Replica.Gravitational.WallInverse
