import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryTransform

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open scoped FourierTransform
def integrand (ν r : ℝ) := phase (ν*r)*ohm r
def J (ν : ℝ) := ∫ r in Set.Ioi (0:ℝ), integrand ν r

theorem freq_norm (ν r : ℝ) : ‖integrand ν r‖ = ‖ohm r‖ := by
  rw [integrand,norm_mul,phase_norm,one_mul]

theorem freq_int (ν : ℝ) : Integrable (integrand ν) := by
  have hc : Continuous (integrand ν) :=
    Continuous.mul (by unfold phase;fun_prop) ohm_cont
  exact ohm_int.norm.mono' hc.aestronglyMeasurable (Eventually.of_forall fun r => (freq_norm ν r).le)

theorem J_bound (ν : ℝ) : ‖J ν‖ ≤ π := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [freq_norm];exact memory.le

theorem J_cont : Continuous J := by
  refine continuous_of_dominated (bound := fun r => ‖ohm r‖)
    (fun ν => (freq_int ν).aestronglyMeasurable.restrict)
    (fun ν => Eventually.of_forall (fun r => (freq_norm ν r).le))
    ohm_int.norm.integrableOn ?_
  exact Eventually.of_forall (fun r => by unfold integrand phase;fun_prop)

theorem inversion (ν : ℝ) : ∫ r, integrand ν r = (2 * π:ℝ) • signal ν := by
  have hp : (0:ℝ) < 2*π := by positivity
  have h : Integrable (𝓕 signal) := by
    rw [show 𝓕 signal = fun t => ohm (2*π*t) from funext transform]
    exact ohm_int.comp_mul_left' hp.ne'
  have he := signal_int.fourierInv_fourier_eq h (signal_cont.continuousAt (x := ν))
  rw [Real.fourierInv_eq_fourier_neg,fourier_real_eq_integral_exp_smul] at he
  have ht : (∫ x, integrand ν (2*π*x)) = signal ν := by
    refine Eq.trans ?_ he
    apply integral_congr_ae;filter_upwards with x
    rw [integrand,phase,transform,smul_eq_mul,show -2*π*x*(-ν) = ν*(2*π*x) by ring]
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hp)] at ht
  exact (inv_smul_eq_iff₀ hp.ne').mp ht

theorem symmetric (ν r : ℝ) : integrand ν (-r) = conj (integrand ν r) := by
  simp [integrand,phase,ohm,←Complex.exp_conj,map_ofNat]

theorem J_real (ν : ℝ) : (J ν).re = π * density ν := by
  have h := integral_add_compl (s := Set.Ioi (0:ℝ)) measurableSet_Ioi (freq_int ν)
  have hi := integral_comp_neg_Ioi 0 (integrand ν)
  rw [neg_zero] at hi
  rw [Set.compl_Ioi,←hi,inversion] at h
  simp_rw [symmetric] at h
  rw [integral_conj] at h
  have k := congrArg Complex.re h
  simp only [Complex.add_re,Complex.conj_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,signal,zero_mul,sub_zero] at k
  unfold J
  linarith

#print axioms integrand
#print axioms J
#print axioms freq_norm
#print axioms freq_int
#print axioms J_bound
#print axioms J_cont
#print axioms inversion
#print axioms symmetric
#print axioms J_real
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
