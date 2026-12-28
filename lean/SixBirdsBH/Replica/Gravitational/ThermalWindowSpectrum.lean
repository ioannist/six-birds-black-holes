import SixBirdsBH.Replica.Gravitational.ThermalWindowBorn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

/-- The measured spectral weight before any choice of time test.
The change of right spectral parameter is ds (s/(2Φ)) on both sides. -/
def gaps (ν : ℝ) :=
  ∫⁻ s in d.side |ν|, ENNReal.ofReal
    (s/(2*d.phi) * if 0 ≤ ν then d.W s (d.low |ν| s) else d.W (d.low |ν| s) s)

theorem identify (ν : ℝ) : d.gaps ν = d.response ν := by
  by_cases hn : 0 ≤ ν
  · simp only [gaps,response,if_pos hn,abs_of_nonneg hn,plus,
      fun s t => (d.both s t).1]
  · simp only [gaps,response,if_neg hn,abs_of_neg (not_le.mp hn),minus,
      fun s t => (d.both s t).2]

def test (a : ℝ → ℂ) (T ω ν : ℝ) :=
  (↑(1/√2:ℝ):ℂ) * (∫ t in (0:ℝ)..T, a t * phase (ω-ν) t)

def signal (a : ℝ → ℂ) (T : ℝ) :=
  ∫⁻ ω in Set.Icc (1:ℝ) 3, ENNReal.ofReal ω *
    (∫⁻ ν, d.gaps ν * ENNReal.ofReal (‖test a T ω ν‖^2))

theorem amplitude (η T ω ν : ℝ) :
    ‖test (fun _ => Complex.I*η) T ω ν‖^2 =
    |η|^2/2 * ‖pulse T (ω-ν)‖^2 := by
  have he : ‖(↑(1/√2:ℝ):ℂ)‖^2 = 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,one_pow,sq_sqrt (by norm_num)]
  rw [test,intervalIntegral.integral_const_mul,← pulse,norm_mul,mul_pow,he,
    norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  ring

theorem signal_eq (η T : ℝ) : d.signal (fun _ => Complex.I*η) T = d.born |η| T := by
  unfold signal born
  apply setLIntegral_congr_fun measurableSet_Icc
  intro ω hw
  dsimp only
  have hn : 0 ≤ |η|^2 / 2 := by positivity
  have hx (ν : ℝ) : d.gaps ν * ENNReal.ofReal (‖test (fun _ => Complex.I*η) T ω ν‖^2) =
      ENNReal.ofReal (|η|^2/2) * (d.response ν * ENNReal.ofReal (‖pulse T (ω-ν)‖^2)) := by
    rw [identify,amplitude,ENNReal.ofReal_mul hn,mul_left_comm]
  simp_rw [hx]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hn,rate]
  ac_rfl

end Family

#print axioms Family.gaps
#print axioms Family.identify
#print axioms Family.test
#print axioms Family.signal
#print axioms Family.amplitude
#print axioms Family.signal_eq
end SixBirdsBH.Replica.Gravitational.ThermalWindow
