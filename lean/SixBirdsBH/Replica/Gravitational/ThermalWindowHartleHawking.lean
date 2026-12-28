import SixBirdsBH.Replica.Gravitational.ThermalWindowMeter
import SixBirdsBH.Replica.Gravitational.ThermalWindowSpectrum

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Meter
variable {f : Flow H} (m : Meter f) (d : Family)

/-- The single-insertion Plancherel identity of the uncoupled
two-energy HH matrix element for continuous time tests. -/
def Spectrum (x : f.vac) : Prop :=
  ∀ (T : ℝ), 0 ≤ T → ∀ a : ℝ → ℂ, Continuous a →
    ENNReal.ofReal (‖m.D (∫ s in (0:ℝ)..T, a s • f.W (T-s) (f.V (f.W s x)))‖^2) =
      d.signal a T

theorem single {x : f.vac} (hs : m.Spectrum d x) (ht : 0 ≤ T) :
    d.born |f.η| T = ENNReal.ofReal (‖m.D (f.first x T)‖^2) := by
  rw [← d.signal_eq,← hs T ht _ continuous_const,Flow.first,map_neg,norm_neg]
  rfl

theorem hh_energy (x : f.vac) (hn : ‖x‖ = 1) (hs : m.Spectrum d x)
    {e : ℝ} (he : 0 < e) (h0 : e ≤ (d.r/2304)^2) (hc : |f.η| = d.q e) :
    d.r/8 * e^((3:ℝ)/2) * d.μ^(-70:ℤ) ≤ m.heat (d.clock e) x := by
  have ht := (d.clock_pos he).le
  have hh : |f.η| * d.clock e ^ 2 = 1 := hc.symm ▸ d.at_date he
  have hr := m.residual x hn ht hh
  have hf := m.single d hs ht
  rw [hc] at hr hf
  exact d.transfer he h0 (norm_nonneg _) hf hr (sq_nonneg _)

end Meter

#print axioms Meter.Spectrum
#print axioms Meter.single
#print axioms Meter.hh_energy
end SixBirdsBH.Replica.Gravitational.ThermalWindow
