import SixBirdsBH.Replica.Gravitational.ThermalWindowQuartet
import SixBirdsBH.Replica.Gravitational.HawkingDropKernel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

open scoped ComplexConjugate

theorem norm_profile : (∫ _ω in (1:ℝ)..3, (1/√2:ℝ)^2) = 1 := by
  rw [intervalIntegral.integral_const,div_pow,sq_sqrt (by norm_num)]
  norm_num

theorem vertical (x : ℝ) :
    Complex.normSq (Complex.Gamma (2 + (x:ℂ)*Complex.I)) = G x := by
  have hp (t : ℝ) (ht : 0 < t) :
      Complex.normSq (Complex.Gamma (2+(t:ℂ)*Complex.I)) = G t := by
    rw [gamma_two_vertical_normSq ht,G,if_neg ht.ne']
    ring
  rcases lt_trichotomy 0 x with h|h|h
  · exact hp x h
  · subst x
    have hh : Complex.Gamma 2 = 1 := by
      convert Complex.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
    simp [G]
  · have he := hp (-x) (by linarith)
    rw [evenG,show 2 + ((-x:ℝ):ℂ)*Complex.I = conj (2+(x:ℂ)*Complex.I) by
      simp [Complex.conj_I,map_ofNat],Complex.Gamma_conj,Complex.normSq_conj] at he
    exact he

theorem quartet_eq (s t : ℝ) :
    Complex.normSq (Complex.Gamma (2 + ((s+t:ℝ):ℂ)*Complex.I) *
      Complex.Gamma (2 + ((s-t:ℝ):ℂ)*Complex.I)) / (Complex.Gamma 4).re =
      quartet s t := by
  have hg : Complex.Gamma 4 = 6 := by
    convert Complex.Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial]
  rw [Complex.normSq_mul,vertical,vertical,hg,quartet]
  norm_num

#print axioms norm_profile
#print axioms vertical
#print axioms quartet_eq
end SixBirdsBH.Replica.Gravitational.ThermalWindow
