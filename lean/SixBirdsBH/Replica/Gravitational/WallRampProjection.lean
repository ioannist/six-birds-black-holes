import SixBirdsBH.Replica.Gravitational.WallRampBound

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

structure Projected (hl : 0 < lam) (F : ℝ → ℝ → ℝ) : Prop where
  price : ∀ b : ℝ, 0 ≤ b → ∃ K : ℝ, Kink b K F
  trace : ContDiff ℝ 2 (traceRow hl F)
  adjoint : ∀ f, Continuous f → ContDiff ℝ 2 (adjointRow hl F f)

theorem Smooth.reverse (h : Smooth F) (hf : Continuous f) :
    Family 2 (flipK (fun y x => F x y * f x)) :=
  h.flip.family.mul (Family.base hf 2)

theorem Smooth.rising (h : Smooth F) : Projected hl (upward F) := by
  refine ⟨fun _ hb => h.up hb,rise_regular hl h.family,fun f hf => ?_⟩
  have he : adjointRow hl (upward F) f = traceRow hl (downward (fun y x => F x y * f x)) := by
    funext y
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold upward downward rise fall
    ring
  rw [he]
  exact fall_regular hl (h.reverse hf)

theorem Smooth.falling (h : Smooth F) : Projected hl (downward F) := by
  refine ⟨fun _ hb => h.down hb,fall_regular hl h.family,fun f hf => ?_⟩
  have he : adjointRow hl (downward F) f = traceRow hl (upward (fun y x => F x y * f x)) := by
    funext y
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold upward downward rise fall
    ring
  rw [he]
  exact rise_regular hl (h.reverse hf)

theorem Smooth.project (h : Smooth F) : Projected hl F :=
  ⟨fun b _ => h.price b, full_regular hl h.family, fun _ hf => full_regular hl (h.reverse hf)⟩

theorem Projected.regular (h : Projected hl F) (k : Projected hl G)
    (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (rateDerivative hl F G g) := by
  have hp : ContDiff ℝ 2 (prime hl F G) :=
    ((h.trace.mul k.trace).add (h.adjoint _ k.trace.continuous)).add (k.adjoint _ h.trace.continuous)
  exact (contDiff_const.mul hp).sub (contDiff_const.mul hg)

#print axioms Projected
#print axioms Smooth.reverse
#print axioms Smooth.rising
#print axioms Smooth.falling
#print axioms Smooth.project
#print axioms Projected.regular
end SixBirdsBH.Replica.Gravitational.WallInverse
