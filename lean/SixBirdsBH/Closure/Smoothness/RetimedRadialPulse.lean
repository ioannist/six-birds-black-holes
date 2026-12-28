import SixBirdsBH.Closure.Smoothness.RetimedPulsePrimitive

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

namespace Plateau
open MeasureTheory Real
open scoped ContDiff
variable {δ x : ℝ}

def slope (δ r : ℝ) := δ*p₁ ((r-1/4)/δ)*χ r
def pulse (δ r : ℝ) := -(∫ y in r..1, slope δ y)

theorem slope_cont (δ : ℝ) : Continuous (slope δ) :=
  (continuous_const.mul (primitive_cont.comp
    ((continuous_id.sub continuous_const).div_const δ))).mul smooth.2.continuous

theorem pulse_derivative (δ x : ℝ) : HasDerivAt (pulse δ) (slope δ x) x := by
  have hc := slope_cont δ
  have h := (intervalIntegral.integral_hasDerivAt_left
    (hc.intervalIntegrable x 1) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg
  rw [neg_neg] at h
  exact h

theorem curvature (hδ : 0 < δ) :
    HasDerivAt (deriv (pulse δ)) 1 (1/4) := by
  have hc := ((hasDerivAt_id' (1/4:ℝ)).sub_const (1/4)).div_const δ
  have hd : HasDerivAt p₁ 1 (((1:ℝ)/4-1/4)/δ) := by simpa using primitive_event
  have h := (hd.comp (h:=fun x : ℝ => (x-1/4)/δ) (1/4:ℝ) hc).const_mul δ
  rw [show δ*(1*(1/δ)) = 1 by field_simp] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2)] with t ht
  simp only [(pulse_derivative δ t).deriv,slope,collar.2.2.1 _ (le_of_lt ht),mul_one,
    Function.comp_apply]

theorem slope_bound (hδ : 0 < δ) (x : ℝ) : |slope δ x| ≤ 2*δ := by
  rw [slope,abs_mul,abs_mul,abs_of_pos hδ,abs_of_nonneg (window x).2.2.1]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (primitive_bound _) hδ.le)
    (window x).2.2.2 (window x).2.2.1 (by positivity)).trans_eq (by ring)

theorem pulse_bound (hδ : 0 < δ) : |pulse δ (1/4)| ≤ 2*δ := by
  rw [pulse,abs_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=1/4) (b:=1) (f:=slope δ) (C:=2*δ)
    (fun x _ => by rw [Real.norm_eq_abs]; exact slope_bound hδ x)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  norm_num
  linarith
end Plateau

#print axioms Plateau.slope_cont
#print axioms Plateau.pulse_derivative
#print axioms Plateau.curvature
#print axioms Plateau.slope_bound
#print axioms Plateau.pulse_bound
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
