import SixBirdsBH.Replica.Gravitational.WallRampDiagonal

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

theorem Family.line_weight : Family 2 (fun y x : ℝ => y-x) :=
  (Family.base continuous_id 2).sub (Family.fixed contDiff_id)

include hl in
theorem weighted_family (hf : Family 2 (flipK F)) :
    Family 2 (flipK (weightedLine lam F)) :=
  (hf.mul Family.line_weight).mul (Family.base (density_cont hl) 2)

theorem rise_regular (hf : Family 2 (flipK F)) :
    ContDiff ℝ 2 (traceRow hl (upward F)) := by
  rw [rise_integral hl hf.x_cont]
  exact half_regular (weighted_family hl hf) (fun x => by simp [weightedLine]) _

theorem fall_regular (hf : Family 2 (flipK F)) :
    ContDiff ℝ 2 (traceRow hl (downward F)) := by
  let G (x y : ℝ) := F x y * (y-x)
  have he : Family 2 (flipK G) := hf.mul Family.line_weight
  have hh : traceRow hl (downward F) = fun x => traceRow hl (upward F) x - traceRow hl G x := by
    funext x
    have hc := (on_q hl).int (left (upward_cont hf.x_cont) x)
    have hd := (on_q hl).int (left he.x_cont x)
    rw [traceRow,traceRow,traceRow,←integral_sub hc hd]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    unfold downward upward G
    rw [fall_eq]
    ring
  rw [hh]
  exact (rise_regular hl hf).sub (full_regular hl he)

#print axioms Family.line_weight
#print axioms weighted_family
#print axioms rise_regular
#print axioms fall_regular
end SixBirdsBH.Replica.Gravitational.WallInverse
