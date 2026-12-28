import SixBirdsBH.Replica.Gravitational.WallRampSections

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

def upward (F : ℝ → ℝ → ℝ) (x y : ℝ) := F x y * rise x y
def downward (F : ℝ → ℝ → ℝ) (x y : ℝ) := F x y * fall x y
def weightedLine (lam : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :=
  F x y * (y-x) * bohrRawQDensity lam y

theorem upward_cont (hc : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (upward F)) :=
  hc.mul (show Continuous (Function.uncurry rise) by unfold Function.uncurry rise;fun_prop)

theorem rise_integral (hc : Continuous (Function.uncurry F)) :
    traceRow hl (upward F) = tail (bohrRawRadius lam) (weightedLine lam F) := by
  funext x
  let a := bohrRawRadius lam
  let f (y : ℝ) := upward F x y * bohrRawQDensity lam y
  have hf : Continuous f := (left (upward_cont hc) x).mul (density_cont hl)
  have he : (∫ y in -a..x, f y) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
    intro y hy
    rcases mem_uIcc.mp hy with h|h
    · simp [f,upward,rise,max_eq_right (sub_nonpos.mpr h.2)]
    · have hp : a ≤ |y| := le_trans (show a ≤ -y by linarith [h.2]) (neg_le_abs _)
      simp [f,(bohr_raw_q_density_support hl).2 hp]
  rw [traceRow,q_interval]
  change (∫ y in -a..a, f y) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ x) (hf.intervalIntegrable x _),he,zero_add]
  unfold tail
  refine intervalIntegral.integral_congr ?_
  intro y hy
  rcases mem_uIcc.mp hy with h|h
  · simp [f,upward,rise,weightedLine,max_eq_left (sub_nonneg.mpr h.1)]
  · have hp : a ≤ |y| := h.1.trans (le_abs_self _)
    simp [f,weightedLine,(bohr_raw_q_density_support hl).2 hp]

#print axioms upward
#print axioms downward
#print axioms weightedLine
#print axioms upward_cont
#print axioms rise_integral
end SixBirdsBH.Replica.Gravitational.WallInverse
