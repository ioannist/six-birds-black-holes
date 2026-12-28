import SixBirdsBH.Replica.Gravitational.WallRampEndpoint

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

def flipK (F : ℝ → ℝ → ℝ) (x y : ℝ) := F y x
def dx (F : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (flipK F y) x

theorem flip_cont (h : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (flipK F)) := h.comp continuous_swap

theorem Family.x_cont {n : ℕ} (h : Family n (flipK F)) :
    Continuous (Function.uncurry F) := flip_cont h.cont

theorem Family.x_slope {n : ℕ} (h : Family (n+1) (flipK F)) :
    Family n (flipK (dx F)) := h.slope

theorem Family.x_diff {n : ℕ} (h : Family (n+1) (flipK F)) (x y : ℝ) :
    HasDerivAt (fun z => F z y) (dx F x y) x := (h.diff y x).hasDerivAt

theorem full_regular (h : Family 2 (flipK F)) :
    ContDiff ℝ 2 (traceRow hl F) :=
  whole_regular h.x_cont h.x_slope.x_cont h.x_slope.x_slope.x_cont
    h.x_diff h.x_slope.x_diff _ (on_q hl)

theorem half_regular (h : Family 2 (flipK F)) (hz : ∀ x, F x x = 0) (a : ℝ) :
    ContDiff ℝ 2 (tail a F) :=
  tail_regular h.x_cont h.x_slope.x_cont h.x_slope.x_slope.x_cont
    h.x_diff h.x_slope.x_diff hz a

#print axioms flipK
#print axioms dx
#print axioms flip_cont
#print axioms Family.x_cont
#print axioms Family.x_slope
#print axioms Family.x_diff
#print axioms full_regular
#print axioms half_regular
end SixBirdsBH.Replica.Gravitational.WallInverse
