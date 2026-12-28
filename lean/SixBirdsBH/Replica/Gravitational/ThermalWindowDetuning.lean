import SixBirdsBH.Replica.Gravitational.ThermalWindowResponse
import SixBirdsBH.Replica.Gravitational.ThermalWindowMidpoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

def rate (T ω : ℝ) :=
  ∫⁻ ν, d.response ν * ENNReal.ofReal (‖pulse T (ω-ν)‖^2)

theorem rate_ge (ht : 4 ≤ T) (hw : ω ∈ Set.Icc (1:ℝ) 3) :
    ENNReal.ofReal (d.base*(25/9)*T) ≤ d.rate T ω := by
  let S := Set.Icc (ω-2/T) (ω+2/T)
  have ht0 : 0 < T := by linarith
  have hc : 2/T ≤ 1/2 := (div_le_iff₀ ht0).mpr (by linarith)
  have hx (ν) (hv : ν ∈ S) :
      ENNReal.ofReal (d.base*(5*T/6)^2) ≤
      d.response ν * ENNReal.ofReal (‖pulse T (ω-ν)‖^2) := by
    obtain ⟨hl,hu⟩ := hv
    have hh := d.response_ge (ν := ν) ⟨by linarith [hw.1],by linarith [hw.2]⟩
    have he := capture (x := ω-ν) ht0 (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [ENNReal.ofReal_mul d.base_pos.le]
    exact mul_le_mul' hh (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) he 2))
  have hi := setLIntegral_mono' (μ := volume) measurableSet_Icc hx
  have hh : (ω+2/T)-(ω-2/T) = 4/T := by ring
  have he : (d.base*(5*T/6)^2) * (4/T) = d.base*(25/9)*T := by field_simp;ring
  have hb := d.base_pos
  rw [setLIntegral_const,Real.volume_Icc,hh,← ENNReal.ofReal_mul (by positivity),he] at hi
  exact hi.trans (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))

def born (q T : ℝ) := ∫⁻ ω in Set.Icc (1:ℝ) 3, ENNReal.ofReal (q^2/2*ω)*d.rate T ω

end Family

#print axioms Family.rate
#print axioms Family.rate_ge
#print axioms Family.born
end SixBirdsBH.Replica.Gravitational.ThermalWindow
