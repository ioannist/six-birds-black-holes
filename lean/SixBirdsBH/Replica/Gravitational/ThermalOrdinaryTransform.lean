import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryKernel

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

def density (x : ℝ) : ℝ := 4 * max x 0 * exp (-(2*x))
def signal (x : ℝ) : ℂ := density x

theorem signal_ind : signal = (Set.Ioi 0).indicator (fun x => (weight x : ℂ)) := by
  ext1 x
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from hx)]
    simp [signal,density,weight,max_eq_left hx.le]
  rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (0:ℝ) from hx)]
  simp [signal,density,max_eq_right (not_lt.mp hx)]

theorem signal_int : Integrable signal := by
  rw [signal_ind]
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact Integrable.ofReal weight_int

theorem signal_cont : Continuous signal := by unfold signal density;fun_prop

theorem causal (r : ℝ) :
    (∫ x in Set.Ioi (0:ℝ), phase (-r*x)*weight x) = ohm r := by
  let z : ℂ := 2+r*Complex.I
  have hz : z ≠ 0 := ohm_ne _
  let f (x : ℝ) := -4/z^2 * ((z*x+1) * Complex.exp (-z*x))
  have he (x : ℝ) : phase (-r*x)*weight x = 4*x*Complex.exp (-z*x) := by
    unfold phase weight z
    push_cast
    rw [show -(2+(r:ℂ)*Complex.I)*x = -(2*x) + -r*x*Complex.I by ring,Complex.exp_add]
    ring
  have hder (x : ℝ) (_ : x ∈ Set.Ici 0) : HasDerivAt f (phase (-r*x)*weight x) x := by
    rw [he]
    have h := (hasDerivAt_id (x:ℂ))
    convert (((h.const_mul z).add_const 1).mul (h.const_mul (-z)).cexp).const_mul
      (-4/z^2) |>.comp_ofReal using 1
    simp only [id_eq];field_simp;ring
  have hint : IntegrableOn (fun x => phase (-r*x)*weight x) (Set.Ioi 0) := by
    apply Integrable.mono' weight_int.norm (by unfold phase weight;fun_prop)
    exact Eventually.of_forall (fun x => by simp [phase_norm])
  have ht : Tendsto f atTop (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ => Complex.exp (-z*x)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,show z.re = 2 by simp [z]]
      simpa only [Function.comp_def, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
    have hv : Tendsto (fun x : ℝ => (x:ℂ)*Complex.exp (-z*x)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).mul
        tendsto_exp_neg_atTop_nhds_zero
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      simp only [pow_one,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,show z.re = 2 by simp [z],Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hx]
      rw [mul_assoc,←exp_add,show -x+-x = -2*x by ring]
    have h := ((hv.const_mul z).add hu).const_mul (-4/z^2)
    simp only [mul_zero,add_zero] at h
    exact h.congr (fun x => by dsimp [f];ring)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder hint ht]
  simp [f,z,ohm,neg_div]

theorem transform (t : ℝ) : 𝓕 signal t = ohm (2*π*t) := by
  rw [fourier_real_eq_integral_exp_smul,signal_ind,← causal]
  rw [←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae;filter_upwards with x
  by_cases hx : x ∈ Set.Ioi (0:ℝ)
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,smul_eq_mul,
      show -2*π*x*t = -(2*π*t)*x by ring];rfl
  simp [Set.indicator_of_notMem hx]

#print axioms density
#print axioms signal
#print axioms signal_ind
#print axioms signal_int
#print axioms signal_cont
#print axioms causal
#print axioms transform
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
