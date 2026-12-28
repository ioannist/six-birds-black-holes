import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact scalar return of the specified Gaussian Ramsey apparatus.
The physical source/instrument must earn its characteristic function first.
With H_I=(g/2)*sigma_z*chi*j, the returned pointer visibility is exp(-g²V/2).
The two signed pulses then recover their actual joint covariance, not Bell
fidelity or every possible smoothness test. No desired correlation is assumed.
-/
noncomputable section
set_option autoImplicit false
open Set

namespace SixBirdsBH.Closure.Smoothness.Readout

def visibility (g variance : ℝ) : ℝ := Real.exp (-g^2*variance/2)
def minusProbability (g variance : ℝ) : ℝ := (1-visibility g variance)/2

def observedCorrelation (g zPlus zMinus : ℝ) : ℝ :=
  (Real.log zMinus-Real.log zPlus)/(2*g^2)

theorem visibility_pos (g variance : ℝ) : 0 < visibility g variance := Real.exp_pos _

theorem visibility_le_one {variance : ℝ} (hv : 0 ≤ variance) (g : ℝ) :
    visibility g variance ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  nlinarith [sq_nonneg g]

theorem probability_bounds {variance : ℝ} (hv : 0 ≤ variance) (g : ℝ) :
    0 ≤ minusProbability g variance ∧ minusProbability g variance ≤ 1/2 := by
  have h1 := visibility_le_one hv g
  have h0 := visibility_pos g variance
  unfold minusProbability
  constructor <;> linarith

/-- Two actual signed-pulse variances earn the correlation inversion.
The coupling is fixed and nonzero. g=0 is excluded rather than totalized
division being read as a measurement of a correlation. -/
theorem signed_pulse_return {g : ℝ} (hg : g ≠ 0) (vOutside vInside correlation : ℝ) :
    observedCorrelation g
      (visibility g (vOutside+vInside+2*correlation))
      (visibility g (vOutside+vInside-2*correlation))=correlation := by
  unfold observedCorrelation visibility
  rw [Real.log_exp,Real.log_exp]
  field_simp
  <;> ring

private theorem exp_lipschitz_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x-Real.exp y| ≤ |x-y| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=Real.exp) (f':=Real.exp)
    (fun w (_ : w ∈ Iic (0:ℝ)) => (Real.hasDerivAt_exp w).hasDerivWithinAt)
    (fun w (hw : w ∈ Iic (0:ℝ)) => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos w)]
      exact Real.exp_le_one_iff.mpr hw)
    (convex_Iic (0:ℝ)) hy hx
  simpa only [Real.norm_eq_abs,one_mul] using hh

/-- A derived variance error pays an actual Born-probability error.
Both variances are physical nonnegative quadratic forms. -/
theorem probability_error {variance baseline delta : ℝ}
    (hv : 0 ≤ variance) (hb : 0 ≤ baseline) (hd : 0 ≤ delta)
    (herr : |variance-baseline| ≤ delta) (g : ℝ) :
    |minusProbability g variance-minusProbability g baseline| ≤ g^2*delta/4 := by
  have hx : -g^2*variance/2 ≤ 0 := by nlinarith [sq_nonneg g]
  have hy : -g^2*baseline/2 ≤ 0 := by nlinarith [sq_nonneg g]
  have he := exp_lipschitz_nonpos hx hy
  have ha : |-g^2*variance/2-(-g^2*baseline/2)|=g^2/2*|variance-baseline| := by
    rw [show -g^2*variance/2-(-g^2*baseline/2)=(-g^2/2)*(variance-baseline) by ring,
      abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg g)]
    norm_num
  rw [ha] at he
  have hp : |minusProbability g variance-minusProbability g baseline| =
      |Real.exp (-g^2*variance/2)-Real.exp (-g^2*baseline/2)|/2 := by
    unfold minusProbability visibility
    rw [show (1-Real.exp (-g^2*variance/2))/2-(1-Real.exp (-g^2*baseline/2))/2 =
      -(Real.exp (-g^2*variance/2)-Real.exp (-g^2*baseline/2))/2 by ring,
      abs_div,abs_neg]
    norm_num
  rw [hp]
  have hm := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ g^2/2)
  linarith

/-- Literal hidden fair sign randomization of the second pulse averages the
two visibilities. Both chosen signs have the same resulting record law, so
their observed contrast is zero even if the original covariance was nonzero.
This is an apparatus intervention, not a factorized Gaussian field claim. -/
theorem randomized_sign_zero (g zPlus zMinus : ℝ) :
    observedCorrelation g ((zPlus+zMinus)/2) ((zPlus+zMinus)/2)=0 := by
  simp [observedCorrelation]

#print axioms visibility
#print axioms minusProbability
#print axioms observedCorrelation
#print axioms visibility_pos
#print axioms visibility_le_one
#print axioms probability_bounds
#print axioms signed_pulse_return
#print axioms probability_error
#print axioms randomized_sign_zero

end SixBirdsBH.Closure.Smoothness.Readout
