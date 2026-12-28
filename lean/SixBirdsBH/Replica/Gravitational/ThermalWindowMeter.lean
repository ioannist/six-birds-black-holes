import SixBirdsBH.Replica.Gravitational.ThermalWindowAllPhotons
import SixBirdsBH.Replica.Gravitational.ThermalWindowBudget

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- D = P₁ √H_B on the whole Hilbert space, and the unbounded
energy graph on the evolving vacuum domain at the same time. -/
structure Meter (f : Flow H) where
  D : H →L[ℂ] H
  band : ∀ x : H, ‖D x‖^2 ≤ 3 * ‖x‖^2
  zero : ∀ x ∈ f.vac, D x = 0
  energy : ℝ → f.vac →ₗ[ℂ] H
  project : H →L[ℂ] H
  proj : ‖project‖ ≤ 1
  law : ∀ t (x : f.vac), D (f.U t x) = project (energy t x)

namespace Meter
variable {f : Flow H} (m : Meter f)
def heat (T : ℝ) (x : f.vac) := ‖m.energy T x‖^2

omit [CompleteSpace H] in
theorem measure_le (T : ℝ) (x : f.vac) : ‖m.D (f.U T x)‖ ≤ √(m.heat T x) := by
  rw [heat,Real.sqrt_sq (norm_nonneg _),m.law]
  simpa using (m.project.le_opNorm _).trans (mul_le_mul_of_nonneg_right m.proj
    (norm_nonneg (m.energy T x)))

theorem residual (x : f.vac) (hn : ‖x‖ = 1) (ht : 0 ≤ T) (hT : |f.η| * T^2 = 1) :
    ‖m.D (f.first x T)‖ ≤ √(m.heat T x) + 6*|f.η| := by
  let z := f.U T x - f.W T x - f.first x T
  have he : ‖z‖ ≤ 3 * |f.η| := by
    refine le_trans (f.remainder x.property hn ht) (le_of_eq ?_)
    rw [sq,mul_assoc,mul_assoc,hT,mul_one]
  have hb : ‖m.D z‖ ≤ 2*‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [m.band z]
  have hz : m.D (f.first x T) = m.D (f.U T x) - m.D z := by
    rw [show z = f.U T x - f.W T x - f.first x T from rfl,map_sub,map_sub,
      m.zero _ (f.sector x x.property T)]
    abel
  rw [hz]
  exact (norm_sub_le _ _).trans (add_le_add (m.measure_le T x) (by linarith))
end Meter

#print axioms Meter
#print axioms Meter.heat
#print axioms Meter.measure_le
#print axioms Meter.residual
end SixBirdsBH.Replica.Gravitational.ThermalWindow
